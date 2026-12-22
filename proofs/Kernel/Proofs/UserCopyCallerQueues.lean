import Kernel.Proofs.UserCopyCallerFinish
import Kernel.Proofs.UserCopyCallerFresh

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.CopyGuard
open X86 X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Proofs.Checked.Execution
open Kernel.Proofs.Direct.RunGuardCold.Fresh
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

theorem readQueue : QueueRow (fun r _ _ _ => r = 0) Assembly.Slice.MayPark := by
  intro w e sig b j i n ip entry call ok queue
  have nr : regRax (traceWith e sig b j).cpu = 0 := BitVec.eq_of_toNat_eq (by rw [ok]; rfl)
  obtain ⟨_,pos,plan⟩ := VisitRead.readRepliedLocalChecked entry.backedVisit.forgetBacking call nr
  exact VisitWrite.finishQueueChecked entry call (by rw [nr]; unfold Assembly.Slice.RetryNumber; decide)
    (by rw [nr]; decide) pos plan queue

theorem writeQueue : QueueRow (fun r _ _ _ => r = 1) Assembly.Slice.MayPark := by
  intro w e sig b j i n ip entry call ok queue
  have nr : regRax (traceWith e sig b j).cpu = 1 := BitVec.eq_of_toNat_eq (by rw [ok]; rfl)
  obtain ⟨_,pos,plan⟩ := VisitWrite.repliedLocalChecked entry.backedVisit.forgetBacking call nr
  exact VisitWrite.finishQueueChecked entry call (by rw [nr]; unfold Assembly.Slice.RetryNumber; decide)
    (by rw [nr]; decide) pos plan queue

theorem readvQueue : QueueRow (fun r _ _ _ => r = 2) Assembly.Slice.MayPark := by
  intro w e sig b j i n ip entry call ok queue
  have nr : regRax (traceWith e sig b j).cpu = 2 := BitVec.eq_of_toNat_eq (by rw [ok]; rfl)
  obtain ⟨_,pos,plan⟩ := VectorVisit.readvRepliedLocalChecked entry.backedVisit.forgetBacking call nr
  exact VisitWrite.finishQueueChecked entry call (by rw [nr]; unfold Assembly.Slice.RetryNumber; decide)
    (by rw [nr]; decide) pos plan queue

theorem writevQueue : QueueRow (fun r _ _ _ => r = 3) Assembly.Slice.MayPark := by
  intro w e sig b j i n ip entry call ok queue
  have nr : regRax (traceWith e sig b j).cpu = 3 := BitVec.eq_of_toNat_eq (by rw [ok]; rfl)
  obtain ⟨_,pos,plan⟩ := VectorWriteVisit.writevRepliedLocalChecked entry.backedVisit.forgetBacking call nr
  exact VisitWrite.finishQueueChecked entry call (by rw [nr]; unfold Assembly.Slice.RetryNumber; decide)
    (by rw [nr]; decide) pos plan queue

end Kernel.Proofs.Direct.CopyGuard
