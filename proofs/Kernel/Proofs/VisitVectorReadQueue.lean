import Kernel.Proofs.AssemblyQueueRow
import Kernel.Proofs.VisitWriteQueue
import Kernel.Proofs.VisitVectorReadLocalBody

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold.Fresh.VectorVisit
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.NetRun.DenialVisit
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

theorem readvQueue : QueueRow (fun r _ _ _ => r = 2) Assembly.Slice.MayPark := by
  intro w e sig b j i n ip entry call ok queue
  have nr : regRax (traceWith e sig b j).cpu = 2 := BitVec.eq_of_toNat_eq (by rw [ok]; rfl)
  obtain ⟨_,pos,plan⟩ := readvRepliedLocal entry.backedVisit.forgetBacking call nr
  exact VisitWrite.finishQueue entry call (by rw [nr]; unfold Assembly.Slice.RetryNumber; decide)
    (by rw [nr]; decide) pos plan queue

end Kernel.Proofs.Direct.RunGuardCold.Fresh.VectorVisit
