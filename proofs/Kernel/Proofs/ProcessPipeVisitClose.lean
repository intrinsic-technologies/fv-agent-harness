import Kernel.Proofs.ProcessPipeVisitAssemble
import Kernel.Proofs.ProcessPipeVisitCallback
import Kernel.Proofs.ProcessPipeVisitProject
import Kernel.Proofs.ProcessPipeVisitQuiet
import Kernel.Proofs.ProcessPipeVisitScan
import Kernel.Proofs.ProcessPipeVectorCarry
import Kernel.Proofs.BlockedOriginConnect
import Kernel.Proofs.PipeRetryCommit
import Kernel.Proofs.PipeRetryLocal
import Kernel.Proofs.ProcessRingsLocal

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessPipeVisit
open PipeRetry ProcessPipeCall
set_option autoImplicit false
set_option maxRecDepth 8192

theorem throughOfPlans
    (scalars : FreshBound (fun n => n < 2)) (vectors : FreshBound (fun n => n = 2 ∨ n = 3))
    (others : OtherBound) (scalarPlan : SleepingPlan)
    (otherPlan : UnselectedPlan) (unselected : StrongUnselectedRetry)
    (vectorPlan : ProcessPipeVector.HistoryWithKernel Sleepers)
    (byUser : RestartByUser) (byStore : RestartWithFrames) : VisitThrough := by
  have slow : OtherPlans := otherPlans (fun _ row => SlotModel.SysTransition.BootRows.park row)
  have users : UserHistory := userHistory scalars vectors others
    (scalarSleeping scalarPlan otherPlan) vectorPlan slow byUser
  have retry : CallbackAtTransfer := callbackAtTransfer (sleepingTransfer scalarPlan)
    unselected (ProcessPipeVector.historyWith vectorPlan) (OtherPlans.callbacks slow)
  have scan : ApproachThrough :=
    approachThrough retry scanCarries advanceCarries byStore silentCarries
  intro w e sig b k t p wr xs l boot
  dsimp only
  intro first cov lt event
  exact visitThrough users freshCarries scalars vectors others scan boot first cov lt event

end Kernel.Proofs.Direct.ProcessPipeVisit
