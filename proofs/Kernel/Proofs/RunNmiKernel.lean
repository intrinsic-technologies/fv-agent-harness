import Kernel.Proofs.RunNmiPair
import Kernel.Proofs.SlotModelContext

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunNmi
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions DescriptorRead InterruptReplay
open scoped X86.Machine.Hardware X86.Runtime.Syntax
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 750000

variable {a b c d : PlatformState} {e : PlatformEnv} {w : InitialWorld}
variable {sig : SignalSchedule} {i : Nat} {o r : StepObs} {s : BusCpu}
variable {n : Bool} {x : X86.State Ram} {inst : Bindings}

structure KernelEntry (n : Bool) (b : PlatformState) : Prop where
  zero : b.cpu.CPL = 0
  cs : b.cpu.CS.selector = 8
  loaded : DescriptorRead.loaded b.cpu.CS 8 0x00af9b000000ffff = kcs
  ss : b.cpu.SS.selector = if n then 0 else 16
  valid : b.cpu.SS.descriptor_valid = some (!n)
  stack : if n then nullStack b.cpu.SS = b.cpu.SS
          else DescriptorRead.loaded b.cpu.SS 16 0x00cf93000000ffff = kss

theorem KernelEntry.slot (h : SlotModel.Ready w e b) (g : SlotModel.Segments b) :
    KernelEntry false b :=
  ⟨h.core.priv,g.cs,g.loadedCS,g.ss,g.valid,g.loadedSS⟩

theorem KernelEntry.trap (h : SlotModel.Ready w e b) (cs : b.cpu.CS = kcs)
    {old : Segment} (ss : b.cpu.SS = nullDataSegment old) : KernelEntry true b := by
  refine ⟨h.core.priv,?_,?_,?_,?_,?_⟩
  · rw [cs]; rfl
  · rw [cs]; rfl
  all_goals rw [ss]; rfl

omit [Kernel.Proofs.NetworkConfig] in
theorem KernelEntry.raise (g : KernelEntry n b) (sig : Option AsyncSignal) :
    KernelEntry n (raiseSignal sig b) := by
  rcases sig with _ | (_ | _) <;> exact ⟨g.zero,g.cs,g.loaded,g.ss,g.valid,g.stack⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem KernelEntry.validSS (g : KernelEntry n b) :
    ∃ k, Is_Null_Segment_Selector b.cpu.SS.selector = .ok k ∧
      b.cpu.SS.descriptor_valid = some (!k) := by
  refine ⟨n,?_,g.valid⟩
  rw [g.ss]
  cases n <;> rfl

theorem kernelSource (h : SlotModel.Ready w e b) (g : KernelEntry n b)
    (text : inText b.cpu.RIP) (go : Resume.Eligible sig i b) :
    Source e (raiseSignal (sig i) b) := by
  have p := h.raise (sig i)
  have z := g.raise (sig i)
  have q := p.run
  have t := p.tables
  refine ⟨⟨p.access,
    ⟨⟨⟨t.gdtr,t.idtr,t.tr,t.ldtr,t.installed⟩,p.backed,z.loaded,p.core.stack,z.validSS,
      p.vmx,q.active,q.singleStep,q.taskSwitch,rfl⟩,
      rfl,go.1,q.movss,p.free,p.aet,q.breakpoint,q.busLock⟩⟩,p.code,
    canonical_text _ ?_,p.vm,p.core.seg⟩
  rw [(raised_fields (sig i) b).2.2.2.2.2.1]
  exact text

def kernelLeave (n : Bool) (x : X86.State Ram) (s : BusCpu) : BusCpu :=
  if n then leaveNull x s else leave x s

def KernelReturn (n : Bool) (inst : Bindings) (x : X86.State Ram) (s : BusCpu) : Prop :=
  if n then ReturningNull inst x s else Returning inst x s

theorem KernelReturn.handler (h : KernelReturn n inst x s) : HandlerInput inst x s := by
  cases n
  · exact (show Returning inst x s from h).toHandlerInput
  · exact (show ReturningNull inst x s from h).toHandlerInput

theorem KernelReturn.uniform (h : KernelReturn n (bindAt e a) x (input e a)) :
    Uniform e a (kernelLeave n x (input e a)) := by
  cases n
  · exact (show Returning (bindAt e a) x (input e a) from h).uniform
  · exact (show ReturningNull (bindAt e a) x (input e a) from h).uniform

omit [Kernel.Proofs.NetworkConfig] in
theorem kernelLeave_bus (n : Bool) (x : X86.State Ram) (s : BusCpu) :
    (kernelLeave n x s).external = s.external := by cases n <;> rfl

omit [Kernel.Proofs.NetworkConfig] in
theorem kernelLeave_log (n : Bool) (x : X86.State Ram) (s : BusCpu) :
    NoPort s.traceEventsRev (kernelLeave n x s).traceEventsRev := by
  cases n
  · exact ⟨List.replicate 7 "load",rfl⟩
  · exact ⟨List.replicate 6 "load",rfl⟩

theorem Arrival.kernelReturn (h : Arrival w e sig i b d o) (he : EnvValid c6iMetalLayout e)
    (g : KernelEntry n b) :
    let y := raiseSignal (sig (i+1)) d
    KernelReturn n (bindAt e y) b.cpu (input e y) := by
  let y := raiseSignal (sig (i+1)) d
  have stack : (input e y).SS = b.cpu.SS := (h.saved.raise (sig (i+1))).stack g.zero
  have r := h.handler he
  cases n
  · exact (show Returning (bindAt e y) b.cpu (input e y) from
      ⟨r,g.cs,g.ss,by rw [stack]; exact g.stack⟩)
  · exact (show ReturningNull (bindAt e y) b.cpu (input e y) from ⟨r,g.cs,g.ss⟩)

structure KernelRestored (n : Bool) (b c : PlatformState) : Prop where
  resumes : ResumesAs b.cpu c.cpu
  cs : c.cpu.CS = kcs
  stack : c.cpu.SS = if n then b.cpu.SS else kss
  savedFlags : c.cpu.RFLAGS = expectedNmiSavedRflags b.cpu
  ds : c.cpu.DS = b.cpu.DS
  es : c.cpu.ES = b.cpu.ES
  fs : c.cpu.FS = b.cpu.FS
  gs : c.cpu.GS = b.cpu.GS
  mx : c.cpu.FXSAVE_MXCSR_Mask = b.cpu.FXSAVE_MXCSR_Mask
  debugctl : c.cpu.IA32_DEBUGCTL = b.cpu.IA32_DEBUGCTL

omit [Kernel.Proofs.NetworkConfig] in
theorem kernelRestored (g : KernelEntry n b) (h : SavedRegs b.cpu a.cpu)
    (lv : Nmi.LiveServiced w e a (kernelLeave n b.cpu (input e a)) c r) :
    KernelRestored n b c := by
  have stack : c.cpu.SS = if n then b.cpu.SS else kss := by
    rw [lv.cpu]
    cases n
    · rfl
    · change nullStack a.cpu.SS = b.cpu.SS
      rw [h.stack g.zero]
      exact g.stack
  have sel : c.cpu.SS.selector = b.cpu.SS.selector := by
    rw [stack,g.ss]
    cases n
    · rfl
    · exact g.ss
  have cs : kcs.selector = b.cpu.CS.selector := g.cs.symm
  have res : ResumesAs b.cpu c.cpu := by
    rw [lv.cpu] at sel ⊢
    cases n <;> exact ⟨g.zero.symm,rfl,h.restore,saved_mask b.cpu,h.fp,h.cr2,h.dr6,cs,sel,
      congrArg Get_Segment_Base h.fs,congrArg Get_Segment_Base h.gs,h.sys⟩
  have eq : c.cpu.CS = kcs ∧ c.cpu.RFLAGS = expectedNmiSavedRflags b.cpu ∧
      c.cpu.DS = b.cpu.DS ∧ c.cpu.ES = b.cpu.ES ∧ c.cpu.FS = b.cpu.FS ∧ c.cpu.GS = b.cpu.GS ∧
      c.cpu.FXSAVE_MXCSR_Mask = b.cpu.FXSAVE_MXCSR_Mask ∧
      c.cpu.IA32_DEBUGCTL = b.cpu.IA32_DEBUGCTL := by
    rw [lv.cpu]
    cases n <;> exact ⟨rfl,rfl,h.ds,h.es,h.fs,h.gs,h.mx,h.debugctl⟩
  obtain ⟨code,flags,ds,es,fs,gs,mx,debug⟩ := eq
  exact ⟨res,code,stack,flags,ds,es,fs,gs,mx,debug⟩

end Kernel.Proofs.Direct.RunNmi
