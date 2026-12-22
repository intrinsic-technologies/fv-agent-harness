import Kernel.Proofs.AssemblyLiveReplay
import Kernel.Proofs.VisitTxSendCleanQueue
import Kernel.Proofs.NicBarNetTxTeardownPlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Direct.NetRun.DenialVisit (LiveQueueRow)
open Direct.Assembly.Slice (AnswerStop)
set_option autoImplicit false
set_option maxRecDepth 8192

theorem txLive : LiveQueueRow
    (fun r _ s k => r = 34 ∧ Transport.service KernelLinkMap.pinned s k) AnswerStop := by
  intro w e sig b k i n ip ent call accepts live
  refine Clean.queueOf ?_ ent call accepts live
  intro _ _ _ _ _ _ _ _ _ _ issued cut tables head clean
  exact Teardown.plan issued cut tables head clean

end Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx
