import Kernel.Proofs.FsRecoveryPutHeaders
import Kernel.Proofs.FsRunEnds

namespace Kernel.Proofs.Direct.SlotModel.FsRecovery.Close
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.KernelObjects.FdPipe
open Kernel.Proofs.Direct.FsRun (Ends contributes total_positive)
set_option autoImplicit false
set_option maxHeartbeats 330000
set_option maxRecDepth 8192

variable {m n : Ram} {off : Nat} {j : Fin 128} {p : Fin 16}

structure Adjusted (m n : Ram) (p : Fin 16) (j : Fin 128) : Prop where
  read : (pipeHeader n p).readers + contributes m p 3 j =
    (pipeHeader m p).readers + contributes n p 3 j
  write : (pipeHeader n p).writers + contributes m p 4 j =
    (pipeHeader m p).writers + contributes n p 4 j
  used : (pipeHeader n p).used =
    if (pipeHeader n p).readers + (pipeHeader n p).writers = 0 then 0 else 1

theorem SameEnds.adjusted (h : SameEnds m n p) (ends : Ends m)
    (rd : contributes m p 3 j = contributes n p 3 j)
    (wr : contributes m p 4 j = contributes n p 4 j) : Adjusted m n p j := by
  obtain ⟨used,r,w⟩ := h.fields
  exact ⟨by rw [r,rd],by rw [w,wr],by rw [used,r,w,ends.active]⟩

theorem Reduced.balance (h : Reduced m n p off) (pos : 0 < (count m p off).toNat) :
    (count n p off).toNat + 1 = (count m p off).toNat := by
  rw [h.changed,BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 1 ≤ _; exact pos))]
  change (count m p off).toNat - 1 + 1 = _
  omega

theorem Reduced.empty (h : Reduced m n p off) (ho : off = 4 ∨ off = 8) :
    emptyAfter m p off ↔ (pipeHeader n p).readers + (pipeHeader n p).writers = 0 := by
  rw [emptyAfter,← h.changed,← h.same]
  change _ ↔ (count n p 4).toNat + (count n p 8).toNat = 0
  have zero (v : BitVec 32) : v.toNat = 0 ↔ v = 0#32 :=
    ⟨fun e => BitVec.eq_of_toNat_eq e,fun e => congrArg BitVec.toNat e⟩
  rcases ho with rfl | rfl <;> simp [zero,and_comm]

theorem Reduced.active (h : Reduced m n p off) (ho : off = 4 ∨ off = 8)
    (busy : (pipeHeader m p).used = 1) :
    (pipeHeader n p).used =
      if (pipeHeader n p).readers + (pipeHeader n p).writers = 0 then 0 else 1 := by
  change (count n p 0).toNat = _
  rw [h.used]
  by_cases e : emptyAfter m p off
  · rw [ite_eq_left e,ite_eq_left ((h.empty ho).mp e)]
    rfl
  · rw [ite_eq_right e,ite_eq_right (fun eq => e ((h.empty ho).mpr eq))]
    exact busy

theorem Reduced.read (h : Reduced m n p 4) (ends : Ends m)
    (old : (openFile m j).refs ≠ 0) (free : (openFile n j).refs = 0)
    (kind : (openFile m j).kind = 3) (object : (openFile m j).obj = p.val) :
    Adjusted m n p j := by
  have pos : 0 < (pipeHeader m p).readers := by
    rw [ends.readers]
    exact total_positive old kind object
  have rd : (pipeHeader n p).readers + 1 = (pipeHeader m p).readers := h.balance pos
  have wr : (pipeHeader n p).writers = (pipeHeader m p).writers := congrArg BitVec.toNat h.same
  refine ⟨?_,?_,h.active (.inl rfl) (ends.holds old (.inl kind) object)⟩
  · simpa [contributes,old,kind,object,free] using rd
  · simpa [contributes,kind,free] using wr

theorem Reduced.write (h : Reduced m n p 8) (ends : Ends m)
    (old : (openFile m j).refs ≠ 0) (free : (openFile n j).refs = 0)
    (kind : (openFile m j).kind = 4) (object : (openFile m j).obj = p.val) :
    Adjusted m n p j := by
  have pos : 0 < (pipeHeader m p).writers := by
    rw [ends.writers]
    exact total_positive old kind object
  have rd : (pipeHeader n p).readers = (pipeHeader m p).readers := congrArg BitVec.toNat h.same
  have wr : (pipeHeader n p).writers + 1 = (pipeHeader m p).writers := h.balance pos
  refine ⟨?_,?_,h.active (.inr rfl) (ends.holds old (.inr kind) object)⟩
  · simpa [contributes,kind,free] using rd
  · simpa [contributes,old,kind,object,free] using wr

end Kernel.Proofs.Direct.SlotModel.FsRecovery.Close
