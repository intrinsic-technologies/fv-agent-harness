import Kernel.Proofs.AssemblyQueueRow
import Kernel.Proofs.VisitReadFreshLocal
import Kernel.Proofs.VisitWriteQueue

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitRead
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.NetRun.DenialVisit
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem readQueue : QueueRow (fun r _ _ _ => r = 0) Assembly.Slice.MayPark := by
  intro w e sig b j i n ip entry call ok queue
  have nr : regRax (traceWith e sig b j).cpu = 0 := BitVec.eq_of_toNat_eq (by rw [ok]; rfl)
  obtain ⟨cost,pos,plan⟩ := readRepliedLocal entry.backedVisit.forgetBacking call nr
  have eligible : Assembly.Slice.RetryNumber (regRax (traceWith e sig b j).cpu) := by
    rw [nr]
    unfold Assembly.Slice.RetryNumber
    exact List.Mem.head _
  exact VisitWrite.finishQueue entry call eligible (by rw [nr]; decide) pos plan queue

end Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitRead
