import Kernel.Proofs.RunServiceSwitch
import Kernel.Proofs.RunServiceTrapExit

namespace Kernel.Proofs.Direct.RunService
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open SlotModel.SysTransition (TrapExitStep)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 260000

def Registration (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState)
    (k : Nat) (x : PlatformState) : Prop :=
  Unused e sig b k x ∨ EgressRun.Registered x

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b x d y : PlatformState} {k j h : Nat} {o r : StepObs}
    {t : BusCpu} {i : Fin 16} {f : Addr} {K : Check}

theorem Managed.registration (s : Managed e sig b h k x) : Registration e sig b k x :=
  .inr s.registered

variable [Kernel.Proofs.NetworkConfig]

theorem Registration.retire (a : Registration e sig b k x) (hb : Booted pin w e b)
    (s : Scheduled e sig b k x) (ret : UserRun.Retired w e sig k x i t) :
    Registration e sig b (k+1) (complete e (raiseSignal (sig k) x) t).1 :=
  a.imp (fun old => old.user hb ret) fun old => old.user hb.1 s.armed.events ret

theorem Registration.roundTrip (a : Registration e sig b k x) (hb : Booted pin w e b)
    (irq : RunNmi.UserRoundTrip i w e sig k x d y o r) :
    Registration e sig b (k+1) d ∧ Registration e sig b (k+2) y := by
  rcases a with old | old
  · exact ⟨.inl (old.edge hb irq.trip.enter irq.trip.delivery.quiet.2.2),.inl (old.nmi hb irq)⟩
  · obtain ⟨mid,done⟩ := irq.registered old
    exact ⟨.inr mid,.inr done⟩

theorem Registration.through (a : Registration e sig b k x) (hb : Booted pin w e b)
    (path : Span e sig K k x j y)
    (check : ∀ {l u v obs}, K l u v obs → QuietCpu e sig l u v obs) :
    Registration e sig b j y :=
  a.imp (fun off => off.through hb path fun s => (check s).empty)
    fun reg => reg.through path fun s => (check s).register

theorem Registration.kernel (a : Registration e sig b k x) (hb : Booted pin w e b)
    (path : Span e sig (SlotModel.KernelChecked w e sig) k x j y) :
    Registration e sig b j y :=
  a.through hb path fun s => .kernel s

theorem QuietCpu.exit (s : SlotModel.ExitStep w e sig i f k x y o) : QuietCpu e sig k x y o :=
  ⟨s.priv,s.live.quiet.2.2,.exit s,.exit s⟩

theorem QuietCpu.trapExit (s : TrapExitStep w e sig i f k x y o) : QuietCpu e sig k x y o :=
  ⟨s.priv,s.live.quiet.2.2,.trapExit s,s.elim EgressRun.RegisterStep.trap
    EgressRun.RegisterStep.nullSysret⟩

end Kernel.Proofs.Direct.RunService
