import Kernel.Proofs.RunServiceCall
import Kernel.Proofs.RunServiceExit
import Kernel.Proofs.EgressRunRegisterTrap
import Kernel.Proofs.RunNmiRegistered
import Kernel.Proofs.RunServiceMarked

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunService
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions RunSecurity
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

structure Managed (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState)
    (h k : Nat) (x : PlatformState) : Prop extends Marked e sig b h k x where
  registered : EgressRun.Registered x

variable {I : Invariant} {e : PlatformEnv} {sig : SignalSchedule} {w : InitialWorld}
  {b x y d : PlatformState} {k j h : Nat} {o r : StepObs} {i : Fin 16}
  {t : BusCpu} {Q : View → Prop}

theorem Managed.first (a : Initialized e sig b k x)
    (first : Kernel.Proofs.Checked.FirstUser (traceWith e sig b) k) (words : Counters x.cpu.external 0)
    (markers : DmaRun.Markers x.cpu.external) (regs : EgressRun.Registered x) :
    Managed e sig b 0 k x ∧ EgressRun.UserDebt w (traceWith e sig b) (obsWith e sig b) k x := by
  obtain ⟨owner,debt⟩ := Marked.first (w := w) a first words markers
  exact ⟨⟨owner,regs⟩,debt⟩

theorem Managed.retire (a : Managed e sig b h k x) (hb : Booted pin w e b)
    (ret : UserRun.Retired w e sig k x i t) :
    Managed e sig b h (k+1) (complete e (raiseSignal (sig k) x) t).1 :=
  ⟨a.toMarked.retire hb ret,a.registered.user hb.1 a.armed.events ret⟩

theorem Managed.kernel (a : Managed e sig b h k x)
    (hb : Booted pin w e b) (cov : CoveredPrefix e sig b k)
    (path : Span e sig (SlotModel.KernelChecked w e sig) k x j y)
    (frame : Frame CounterBytes x.cpu.external y.cpu.external)
    (down : Tx.nicOffline KernelLinkMap.pinned x → Tx.nicOffline KernelLinkMap.pinned y) :
    Managed e sig b h j y :=
  ⟨a.toMarked.kernel hb cov path frame down,a.registered.kernel path⟩

theorem Managed.roundTrip (a : Managed e sig b h k x)
    (hb : Booted pin w e b) (cov : CoveredPrefix e sig b k)
    (irq : RunNmi.UserRoundTrip i w e sig k x d y o r) : Managed e sig b h (k+2) y :=
  ⟨a.toMarked.roundTrip hb cov irq,(irq.registered a.registered).2⟩

theorem Managed.fault (a : Managed e sig b h k x)
    (atK : At I w e sig b k x) (src : UserRun.AtUser w sig k i x)
    (ret : UserRun.Retired w e sig k x i t)
    (trap : UserRun.AtTrap w sig (k+1) i (complete e (raiseSignal (sig k) x) t).1) :
    let z := complete e (raiseSignal (sig k) x) t
    ∃ v, UserFault.Hardware v ∧ Resume.PlanCost e sig (SlotModel.TrapLanding.UserStep w e sig)
      (SlotModel.TrapLanding.cost v) (k+1) z.1 (fun j y =>
        SlotModel.TrapLanding.Dispatched w e i v z.1 y ∧ Managed e sig b h j y) := by
  obtain ⟨v,hardware,plan⟩ := a.toMarked.fault atK src ret trap
  have regs := a.registered.user atK.boot.1 a.armed.events ret
  refine ⟨v,hardware,?_⟩
  apply plan.history.weaken
  rintro j y ⟨path,_,post,next⟩
  exact ⟨post,next,regs.through path fun s => .landing s⟩

end Kernel.Proofs.Direct.RunService
