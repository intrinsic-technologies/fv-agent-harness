import Kernel.Proofs.UserRunLocal
import Kernel.Proofs.RunNmiMarked
import Kernel.Proofs.SysTransitionDelivery

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.UserRun
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.PageTable
open SlotModel.SysTransition (IssuedCall AtDispatchEntry)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {k : Nat} {b c d : PlatformState} {ip sp : Addr} {up : Bool} {i : Fin 16} {o : StepObs}

theorem UserEdge.tick (step : UserEdge w e sig b i k c d o) (hb : Booted pin w e b) :
    RunNmi.UserTick w e sig b k c d o := by
  refine ⟨step.run,step.replay,?_⟩
  intro slot user active
  have eq := Option.some.inj ((step.user user).1.source.slot.active.symm.trans active)
  subst slot
  exact step.localRing hb user

end Kernel.Proofs.Direct.UserRun
