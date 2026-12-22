import Kernel.Proofs.FileExecRows
import Kernel.Proofs.ProcessFilePoolPlanSpec

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles.Exec
open Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open SlotModel.SysTransition (IssuedCall)
open Assembly.Slice (AnswerStop)
set_option autoImplicit false

def PoolPlan : Prop :=
  ∀ {w e sig b j i n ip}, PhysicalEntry LiveQueueVisits w e sig b j i →
    IssuedCall w e sig b j i n ip → ProcessView.nr (traceWith e sig b) j = 23 →
    Resume.PrefixPlan e sig ProcessFilePool.Tick (j+1) (traceWith e sig b (j+1))
      (fun m d => AnswerStop w e sig b j i m d ∨ CommitStop w e sig b j i ip m d)

end Kernel.Proofs.Direct.ProcessFiles.Exec
