import Kernel.Proofs.ProcessRingsPipeAllocQueue
import Kernel.Proofs.UserCopyDescriptorsQuiet
import Kernel.Proofs.VisitDescriptorQueueRow

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.CopyGuard
open X86.Machine Kernel.Spec.Platform Kernel.Proofs.Checked.Execution
set_option autoImplicit false

theorem descriptorsQueue :
    QueueRow (fun r _ _ _ => 27 ≤ r ∧ r ≤ 29) Assembly.Slice.AnswerStop := by
  intro w e sig b k i n ip entry call ok q
  obtain ⟨lo,hi⟩ := ok
  by_cases h27 : (regRax (traceWith e sig b k).cpu).toNat = 27
  · exact pipe2Queue entry call h27 q
  by_cases h28 : (regRax (traceWith e sig b k).cpu).toNat = 28
  · exact dup2Queue entry call h28 q
  exact fcntlQueue entry call (by omega) q

end Kernel.Proofs.Direct.CopyGuard
