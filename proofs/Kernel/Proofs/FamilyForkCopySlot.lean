import Kernel.Proofs.FamilyForkCopy

namespace Kernel.Proofs.Direct.SlotModel
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

slot_rule UserImage.slot_off
slot_rule UserImage.Page.cycle_fork
slot_rule UserImage.Page.kcopy_page_fork

namespace UserImage
open X86 X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Proofs.Direct.UserImage (Invoked Slice journal Returned)
open Kernel.Proofs.Direct.SlotModel.HighCert (FTrack)
open UserRun (SlotBacked)
variable {world : InitialWorld} {D : Addr → Prop}
variable {s d : Fin 16} {x y : View} {ret a b : Addr}

theorem Invoked.copy_fork (h : Invoked ret b a x y) (hw : valid world) (target : ret.toNat < 2^30)
    (src : Slice s a 4096) (dst : Slice d b 4096) (ne : s ≠ d) (dz : d ≠ 0)
    (parent : SlotBacked x.ram s) (child : SlotBacked x.ram d) :
    FTrack world (s ≠ 0) D (journal d) 2577 y (Kernel.Proofs.Direct.UserImage.Returned ret b a x) := by
  have caller : Page.Caller 0x123fe50#64 ret (HighCopy.kva b) b (HighCopy.kva a) a y := by
    refine ⟨h.pc,h.sp,h.dst,h.src,dst.high,src.high,src.separate dst ne,
      by slot_guard [],target,?_,?_⟩
    · rw [h.mem]
      exact word64_at _ _ _
    · intro j hj
      rw [h.high (a+bump j) (src.high.byte hj).1,h.high (b+bump j) (dst.high.byte hj).1]
      exact ⟨parent _ (src.byte hj),child _ (dst.byte hj)⟩
  refine (Page.kcopy_page_fork caller (J := journal d) (D := D)
    (Direct.HighCert.safeSlot hw src.lo src.hi).offKey
    (Direct.HighCert.safeSlot hw dst.lo dst.hi).offKey
    (fun hc _ hk => slot_off hc (src.byte hk))
    (fun _ _ hk => slot_off dz (dst.byte hk))
    (fun _ hj _ _ => dst.byte hj)).weaken fun z q => ?_
  refine ⟨q.pc,q.sp,(h.regs.mono ?_).trans (q.regs.mono ?_),⟨?_,?_⟩⟩
  · simp
  · simp
  · intro j hj
    exact (q.copied j hj).trans (h.high _ (src.high.byte hj).1)
  · refine Frame.trans ?_ (q.frame.mono ?_)
    · rw [h.mem]
      exact Frame.afterWrite _ _ _ (Frame.refl _) (by decide)
        fun _ hp lo hi => hp.1 (by simp only [BitVec.reduceToNat] at lo hi; unfold Window; omega)
    · intro p hp
      exact ⟨hp.2,fun hit => hp.1 (by simp only [Window,BitVec.reduceToNat] at hit ⊢; omega)⟩

end UserImage

slot_rule UserImage.SmallRegs.copy_fork
slot_rule UserImage.SmallLoop.mapped_fork
slot_rule UserImage.Chunks.cycle_fork
slot_rule UserImage.copy_chunks_fork
slot_rule UserImage.LargeRegs.copy_fork
slot_rule UserImage.LargeLoop.mapped_fork
slot_rule UserImage.small_loop_fork
slot_rule UserImage.large_loop_fork
slot_rule UserImage.copy_leaves_fork
slot_rule UserImage.copy_image_fork

end Kernel.Proofs.Direct.SlotModel
