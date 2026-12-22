import Kernel.Proofs.ScheduleRunSwitch
import Kernel.Proofs.SlotModelService
import Kernel.Proofs.UserStateService
import Kernel.Proofs.UserStateCore

namespace Kernel.Proofs.Direct.Schedule
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Machine.Hardware SlotMem
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {s : BusCpu} {w : InitialWorld} {e : PlatformEnv} {b a c : PlatformState} {o : StepObs}
variable {m n : Ram} {i : Option (Fin 16)} {sig : SignalSchedule} {k : Nat}

theorem Input.onRegion [inst : Bindings] (h : Input s) (other : Uart.Bus)
    (hf : Frame InterruptReplay.Region s.external.ram other.ram) :
    Input {s with external := other} := by
  let t := {s with external := other}
  have hc : SlotCore inst t := h.core.transfer rfl
    (hf.mono fun _ p => .inl (.inr (.inl p)))
  have q := h.armed.ready
  have cpu := h.armed.cpu
  have f := hc.machine.env.features t
  refine ⟨⟨⟨cpu.cs,cpu.efer,cpu.cr4,cpu.debug,cpu.aet⟩,
    ⟨q.event,q.active,q.sti,q.movss,q.singleStep,q.taskSwitch,q.breakpoint,q.busLock,
      q.tf,q.rf,q.repeatClear,q.msr⟩,⟨f _,f _,f _,f _,f _,f _⟩,hc⟩,
    h.code.frame (hf.mono fun _ p => .inl (.inl p)),?_⟩
  intro p hp
  change (peek other.ram p).isSome
  rw [hf p (.inl (.inr (.inr hp)))]
  exact h.present p hp

theorem installed_of_image (h : UserState.Image m) (j : Option (Fin 16)) : Installed m j := by
  cases j with
  | none => trivial
  | some t => exact (h.slots t).supervisor

theorem Installed.frame (h : Installed m i) (hf : Frame InterruptReplay.Region m n) :
    Installed n i := by
  cases i with
  | none => trivial
  | some j =>
    exact SlotSupervisor.Branch.frame h (hf.mono fun _ p => .inl (.inr (.inl p)))

def switched (e : PlatformEnv) (a : PlatformState) (j : Option (Fin 16)) : BusCpu :=
  afterWriteCr3 (input e a) (root j)

theorem switch_uniform (h : @Input (bindAt e a) (input e a)) (pc : a.cpu.RIP = 0x2074ec)
    (vmx : a.cpu.VMX_Operation_Mode = .Outside_VMX_Operation)
    (src : a.cpu.GPR[7] = root i) (target : Installed a.cpu.external i) :
    InterruptReplay.Uniform e a (switched e a i) := by
  letI : Bindings := bindAt e a
  have actual : BusStep e a (switched e a i) := (switch_step h pc vmx i src target).1
  refine InterruptReplay.leaveUniform actual rfl ?_
  intro m st hf
  have alt := h.onRegion ⟨m,st,[],[]⟩ hf
  exact ⟨_,(switch_step alt pc vmx i src (target.frame hf)).1,rfl,rfl⟩

variable [Kernel.Proofs.NetworkConfig]

omit [Kernel.Proofs.NetworkConfig] in
theorem switch_service (hw : valid w) (pre : Service.Precise w a)
    (dma : a.nic.cfg.dma = c6iMetalLayout.nicDma) (bar : a.nic.cfg.mmioBase = w.nicMmioBase)
    (h : @Input (bindAt e a) (input e a)) (pc : a.cpu.RIP = 0x2074ec)
    (vmx : a.cpu.VMX_Operation_Mode = .Outside_VMX_Operation)
    (src : a.cpu.GPR[7] = root i) (target : Installed a.cpu.external i) :
    let t := switched e a i
    Nmi.LiveServiced w e a t (complete e a t).1 (complete e a t).2 := by
  letI : Bindings := bindAt e a
  exact SlotModel.liveService hw pre dma bar (switch_uniform h pc vmx src target)
    h.core.rpl (.inl h.core.priv) (Frame.refl _) rfl .same

omit [Kernel.Proofs.NetworkConfig] in
theorem switch_system (sys : UserState.System a.cpu) (e : PlatformEnv) (j : Option (Fin 16)) :
    UserState.System (complete e a (switched e a j)).1.cpu :=
  ⟨⟨sys.cr0,sys.pat,sys.deft,sys.fixed,sys.base,sys.mask⟩,sys.cr4,sys.xcr0,sys.efer,
    sys.star,sys.lstar,sys.fmask,sys.dr7,sys.mxcsrMask,sys.gdtr,sys.idtr,sys.tr,sys.ldtr⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem switch_tracked (hw : valid w)
    (svc : Nmi.LiveServiced w e (raiseSignal (sig k) b) (switched e (raiseSignal (sig k) b) i)
      c o) :
    Live.Tracked w e sig k b c o ∧ Resume.Carries sig k b c ∧
    c.cpu.CR3 = root i ∧ c6iMetalLayout.activeSlotOfCR3 c.cpu.CR3 = i ∧
    Frame InterruptReplay.Region b.cpu.external c.cpu.external := by
  have raised := raised_fields (sig k) b
  have mem := raised.2.2.2.2.1
  have blocked := raised.2.2.2.2.2.2.2.2.1
  have edge : Edge e sig k b c o := svc.exactStep
  have cpu := svc.cpu
  have cr : c.cpu.CR3 = root i := congrArg (·.CR3) cpu
  refine ⟨⟨svc.safe,svc.privateStep,svc.noMmio,svc.quiet,svc.uart,?_,svc.precise,
    edge.timing.2.2.1,?_⟩,?_,cr,cr.symm ▸ active_root i,?_⟩
  · rw [← mem]
    exact svc.fixedFrame hw (Frame.refl _)
  · intro del
    have same : c.cpu.Event_Blocked = b.cpu.Event_Blocked :=
      (congrArg (·.Event_Blocked) cpu).trans blocked
    have flag := del.2
    rw [same,del.1] at flag
    contradiction
  · intro pending
    unfold Resume.Pending at pending
    rw [cpu] at pending
    exact pending
  · rw [← mem]
    exact svc.region hw

end Kernel.Proofs.Direct.Schedule
