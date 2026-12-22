import Kernel.Proofs.RunNmiSlot
import Kernel.Proofs.EntryRestoreRepBus

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunNmi
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions DescriptorRead InterruptReplay EntryRestore.Rep
open scoped X86.Machine.Hardware X86.Runtime.Syntax Kernel.Proofs.Direct.Schedule.SlotMem
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000

variable {a b c d : PlatformState} {e : PlatformEnv} {w : InitialWorld}
variable {sig : SignalSchedule} {i : Nat} {o r : StepObs} {n : Bool}

theorem repEntry (h : Live.Ready w e (normalized b)) : KernelEntry false b := by
  have g : SlotModel.Segments b := .kernel h.cpu.core.cs h.context.ss
  exact ⟨h.cpu.core.priv,g.cs,g.loadedCS,g.ss,g.valid,g.loadedSS⟩

theorem repSource (h : Live.Ready w e (normalized b)) (pt : BootPT.Ready b.cpu.external)
    (root : b.cpu.CR3 = 0x1a00000) (ip : inText b.cpu.RIP) (go : Resume.Eligible sig i b) :
    Source e (raiseSignal (sig i) b) := by
  have p : SlotModel.Ready w e (normalized (raiseSignal (sig i) b)) := by
    rw [normalize_raise]
    exact (SlotModel.Ready.ofLive h ⟨pt,.inl root⟩).raise _
  have z := (repEntry h).raise (sig i)
  have q := p.run
  have t := p.tables
  have m := p.access.machine
  refine ⟨⟨⟨⟨⟨m.cr0,m.pat,m.deft,m.fixed,m.base,m.mask⟩,m.env,m.cr4,m.nxe,m.lme,m.lma,m.cr3⟩,
    p.access.flat,p.access.cpl,p.access.debug,p.access.boot,p.access.root⟩,
    ⟨⟨⟨t.gdtr,t.idtr,t.tr,t.ldtr,t.installed⟩,p.backed,z.loaded,p.core.stack,z.validSS,
      p.vmx,q.active,q.singleStep,q.taskSwitch,rfl⟩,
      rfl,go.1,q.movss,p.free,p.aet,q.breakpoint,q.busLock⟩⟩,p.code,
    canonical_text _ ?_,?_,p.core.seg⟩
  · rw [(raised_fields (sig i) b).2.2.2.2.2.1]
    exact ip
  · rw [← PrepNmi.clean_bit _ 17 (by decide)]
    exact p.vm

namespace KernelTrip
variable (h : KernelTrip n w e sig i b d c o r)
include h

theorem landing : d.cpu.CPL = 0 ∧ d.cpu.CR3 = b.cpu.CR3 := by
  rw [h.enter.cpu]
  exact ⟨rfl,(raised_fields (sig i) b).2.2.2.2.2.2.2.1⟩

theorem cr3 : c.cpu.CR3 = b.cpu.CR3 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,sys⟩ := h.resumes
  exact sys.2.1

theorem normalizedFlags : (normalized c).cpu.RFLAGS = (normalized b).cpu.RFLAGS := by
  change PrepNmi.clean c.cpu.RFLAGS = PrepNmi.clean b.cpu.RFLAGS
  rw [h.savedFlags,PrepNmi.clean_saved]

theorem repRun (pre : Live.Ready w e (normalized b)) :
    Prelude.ExecutionReady {(normalized c).cpu with Current_Event := .No_Event} := by
  letI : Bindings := bindAt e (raiseSignal (sig (i+1)) d)
  have q := h.handler.armed.ready
  have tf : Prelude.RFLAGS.TrapFlagClear (normalized c).cpu.RFLAGS := by
    rw [h.normalizedFlags]; exact pre.cpu.run.tf
  have rf : Prelude.RFLAGS.ResumeFlagClear (normalized c).cpu.RFLAGS := by
    rw [h.normalizedFlags]; exact pre.cpu.run.rf
  unfold normalized at tf rf ⊢
  rw [h.leave.cpu] at tf rf ⊢
  cases n <;> exact ⟨rfl,q.active,q.sti,q.movss,q.singleStep,q.taskSwitch,q.breakpoint,q.busLock,
    tf,rf,rfl,q.msr⟩

theorem repCore (hw : valid w) (he : EnvValid c6iMetalLayout e)
    (root : b.cpu.CR3 = 0x1a00000) (tick : Addr) :
    EntryCore (mkStepBindings e.staticBindings tick) (input e (normalized c)) := by
  have s := h.atTime hw he tick
  have m := s.machine
  refine ⟨⟨⟨m.cr0,m.pat,m.deft,m.fixed,m.base,m.mask⟩,m.env,m.cr4,m.nxe,m.lme,m.lma,m.cr3⟩,
    h.cs,s.priv,s.debug,s.seg,?_,s.stack⟩
  change LowMap _ c.cpu.external c.cpu.CR3
  rw [h.cr3,root]
  exact LowMap.boot (inst := mkStepBindings e.staticBindings tick) s.mapping.boot

end KernelTrip

theorem repReady (he : EnvValid c6iMetalLayout e) (pre : Live.Ready w e (normalized b))
    (root : b.cpu.CR3 = 0x1a00000) (h : KernelTrip false w e sig i b d c o r) :
    Live.Ready w e (normalized c) := by
  have hw := pre.cpu.world
  have t := h.tables hw
  refine ⟨⟨hw,h.immutable hw,h.present hw pre.cpu.present,h.repCore hw he root,h.repRun pre,
    h.aet,?_,h.trip.restore.unblocked,h.vmx,h.event⟩,
    ⟨⟨t.gdtr,t.idtr,t.tr,t.ldtr,t.installed⟩,h.backed hw,h.stack,h.vmx,?_,?_⟩,
    ⟨h.leave.precise.dma,h.leave.precise.ready⟩,?_,?_⟩
  · rw [interruptFlag,h.normalizedFlags]; exact pre.cpu.masked
  · change (normalized c).cpu.RFLAGS.extractLsb' 14 1 = 0
    rw [h.normalizedFlags]; exact pre.context.nt
  · change (normalized c).cpu.RFLAGS.extractLsb' 17 1 = 0
    rw [h.normalizedFlags]; exact pre.context.vm
  · change c.nic.cfg.dma = _
    rw [h.cfg]; exact pre.dma
  · change c.nic.cfg.mmioBase = _
    rw [h.cfg]; exact pre.bar

structure RepRoundTrip (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (i : Nat) (b d c : PlatformState) (o r : StepObs) : Prop extends
    KernelTrip false w e sig i b d c o r where
  ready : Live.Ready w e (normalized c)
  flags : c.cpu.RFLAGS = expectedNmiSavedRflags b.cpu
  ss : c.cpu.SS = kss

theorem repRoundTrip (he : EnvValid c6iMetalLayout e) (h : Live.Ready w e (normalized b))
    (pt : BootPT.Ready b.cpu.external) (root : b.cpu.CR3 = 0x1a00000)
    (ip : inText b.cpu.RIP) (go : Resume.Eligible sig i b) :
    ∃ d c o r, RepRoundTrip w e sig i b d c o r := by
  have pre : Service.Precise w b := ⟨h.precise.dma,h.precise.ready⟩
  obtain ⟨d,c,o,r,p⟩ := kernelTrip h.cpu.world he (repSource h pt root ip go)
    (repEntry h) pre h.dma h.bar go
  exact ⟨d,c,o,r,p,repReady he h root p,p.savedFlags,p.stack⟩

end Kernel.Proofs.Direct.RunNmi
