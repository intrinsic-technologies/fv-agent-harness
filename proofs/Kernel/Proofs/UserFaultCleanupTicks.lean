import Kernel.Proofs.UserFaultCleanupControl
import Kernel.Proofs.UserFaultCleanupService
import Kernel.Proofs.Assembly

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FaultDispatch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k j n : Nat}
  {base b c : PlatformState} {o : StepObs} {post : Resume.Post}

theorem CleanupStep.tick (h : CleanupStep w e sig k b c o) (pc : RunControl b) :
    Assembly.Tick w e sig base k b c o :=
  ⟨h.priv.1,pc,h.run,h.modelReplay,.inl h.live.uart⟩

theorem ControlledCleanup.tick (h : ControlledCleanup w e sig k b c o) :
    Assembly.Tick w e sig base k b c o :=
  h.1.tick h.2

theorem ControlledCleanup.path (path : Span e sig (ControlledCleanup w e sig) k b j c) :
    Span e sig (CleanupStep w e sig) k b j c :=
  path.map fun _ _ _ _ _ hit => hit.1

theorem ControlledCleanup.ticks
    (plan : Resume.PlanCost e sig (ControlledCleanup w e sig) n k b post) :
    Resume.PlanCost e sig (Assembly.Tick w e sig base) n k b
      (fun j c => Span e sig (CleanupStep w e sig) k b j c ∧ post j c) := by
  apply (plan.history.map (Q := Assembly.Tick w e sig base)
    fun _ _ _ _ _ hit => hit.tick).weaken
  rintro j c ⟨span,_,out⟩
  exact ⟨ControlledCleanup.path span,out⟩

theorem trapTicks
    (plan : Resume.PlanCost e sig (fun j a c o => Trap.Checked w e sig j a c o ∧ RunControl a)
      n k b post) :
    Resume.PlanCost e sig (Assembly.Tick w e sig base) n k b
      (fun j c => Span e sig (CleanupStep w e sig) k b j c ∧ post j c) :=
  ControlledCleanup.ticks (plan.map fun _ _ _ _ _ h => ControlledCleanup.trap h)

end Kernel.Proofs.Direct.SlotModel.FaultDispatch
