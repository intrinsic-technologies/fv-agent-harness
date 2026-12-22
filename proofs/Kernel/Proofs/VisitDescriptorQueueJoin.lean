import Kernel.Proofs.AssemblyQueueRow

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.VisitDescriptor
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.Direct.NetRun.DenialVisit
set_option autoImplicit false

theorem descriptorsQueueOfRows
    (p27 : QueueRow (fun r _ _ _ => r = 27) Assembly.Slice.AnswerStop)
    (p28 : QueueRow (fun r _ _ _ => r = 28) Assembly.Slice.AnswerStop)
    (p29 : QueueRow (fun r _ _ _ => r = 29) Assembly.Slice.AnswerStop) :
    QueueRow (fun r _ _ _ => 27 ≤ r ∧ r ≤ 29) Assembly.Slice.AnswerStop := by
  intro w e sig b k i n ip entry call ok q
  obtain ⟨lo,hi⟩ := ok
  by_cases h27 : (regRax (traceWith e sig b k).cpu).toNat = 27
  · exact p27 entry call h27 q
  by_cases h28 : (regRax (traceWith e sig b k).cpu).toNat = 28
  · exact p28 entry call h28 q
  · exact p29 entry call (by omega) q

end Kernel.Proofs.Direct.SlotModel.VisitDescriptor
