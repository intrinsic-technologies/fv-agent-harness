import Kernel.Proofs.RunServiceManaged
import Kernel.Proofs.RunNmiAtUser
import Kernel.Proofs.UserRunAdvance

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunService
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions RunSecurity
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {I : Invariant} {e : PlatformEnv} {sig : SignalSchedule} {w : InitialWorld}
  {b x d : PlatformState} {k h : Nat} {o : StepObs} {i : Fin 16}

theorem Managed.advance (a : Managed e sig b h k x)
    (atK : At I w e sig b k x) (src : UserRun.AtUser w sig k i x)
    (step : UserRun.Transition w e sig b k x i d o) :
    Managed e sig b h (k+1) d ∧
    (UserRun.AtUser w sig (k+1) i d ∨
      (UserRun.AtTrap w sig (k+1) i d ∧ ∃ v, UserFault.Hardware v ∧
        Resume.PlanCost e sig (SlotModel.TrapLanding.UserStep w e sig)
          (SlotModel.TrapLanding.cost v) (k+1) d (fun j y =>
            SlotModel.TrapLanding.Dispatched w e i v d y ∧ Managed e sig b h j y)) ∨
      (∃ n ip, AtCall w e sig b h k x i n ip d) ∨
      ∃ z r, RunNmi.UserRoundTrip i w e sig k x d z o r ∧
        UserRun.AtUser w sig (k+2) i z ∧ Managed e sig b h (k+2) z) := by
  obtain ⟨t,ret,eq⟩ := step.retirement
  have state : d = (complete e (raiseSignal (sig k) x) t).1 := congrArg Prod.fst eq
  have next : Managed e sig b h (k+1) d := by rw [state]; exact a.retire atK.boot ret
  refine ⟨next,?_⟩
  rcases step.route with (user | trap | ⟨n,ip,issued⟩) | ⟨z,r,irq⟩
  · exact .inl user
  · refine .inr (.inl ⟨trap,?_⟩)
    rw [state] at trap ⊢
    exact a.fault atK src ret trap
  · exact .inr (.inr (.inl ⟨n,ip,issued,next.toMarked,(step.edge.actual a.actual atK.covered).1⟩))
  · exact .inr (.inr (.inr ⟨z,r,irq,irq.atUser src,a.roundTrip atK.boot atK.covered irq⟩))

end Kernel.Proofs.Direct.RunService
