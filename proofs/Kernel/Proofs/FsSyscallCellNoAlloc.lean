import Kernel.Proofs.FsSyscallOfilePut
import Kernel.Proofs.FsRecoveryCloseLoop

namespace Kernel.Proofs.Direct.SlotModel.FsRecovery.Close
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees.Transport
open Kernel.Proofs.KernelObjects.FdPipe Kernel.Proofs.KernelObjects.FdPipe.Linked
open Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Proofs.Direct.FsRecovery.Inode (saved Stack)
open Kernel.Proofs.KernelTables.RuntimeInode.Release (unmark)
open Kernel.Proofs.Direct.SlotModel.FsRecovery.Inode (clearEntry walk)
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
local notation "lm" => KernelLinkMap.pinned

theorem NoAllocation.refl (m : Ram) : NoAllocation m m := fun _ h => h

theorem noAlloc_below {a : Addr} {w : Nat} (m : Ram) (v : BitVec w)
    (hi : a.toNat + w/8 ≤ 0x212960) : NoAllocation m (memStore m a v) :=
  NoAllocation.away m v (by omega) (fun _ => .inl (by omega))

theorem noAlloc_above {a : Addr} {w : Nat} (m : Ram) (v : BitVec w)
    (lo : 0x2159ac ≤ a.toNat) (hi : a.toNat + w/8 ≤ 2^64) : NoAllocation m (memStore m a v) :=
  NoAllocation.away m v hi (fun q => .inr (by have := q.isLt; omega))

theorem noAlloc_stack {s : Addr} {n : Nat} (st : Room s n) (h8 : 8 ≤ n) (m : Ram) (v : BitVec 64) :
    NoAllocation m (memStore m (s-8) v) := by
  have prev := (st.inode h8).prev
  have b := st
  unfold Room at b
  exact noAlloc_above m v (by omega) (by omega)

theorem noAlloc_unmark (m : Ram) {b : Nat} (hb : b < 2^32) : NoAllocation m (unmark m b) := by
  unfold unmark
  apply noAlloc_above
  · unfold bitmapAddr; rw [BitVec.toNat_ofNat]; omega
  · unfold bitmapAddr; rw [BitVec.toNat_ofNat]; omega

theorem inodeAddr_big {i : Nat} (hi : i < 2^32) : (inodeAddr i).toNat = 0x222ae0 + 8296 * i :=
  addr_nat (by omega)

theorem inodeField_big {i c : Nat} (hi : i < 2^32) (hc : c < 8296) :
    (inodeAddr i + BitVec.ofNat 64 c).toNat = 0x222ae0 + 8296 * i + c := by
  rw [addr_sum _ _ (by rw [inodeAddr_big hi]; omega),inodeAddr_big hi]

theorem noAlloc_clearEntry (r : Ram) {i j : Nat} (hi : i < 2^32) (hj : j < 2048) :
    NoAllocation r (clearEntry r i j) := by
  have hb : (blkAddr i j).toNat = 0x222ae0 + 8296 * i + 104 + 4 * j := addr_nat (by omega)
  show NoAllocation r (if inoBlk r i j = 0 then r else
    memStore (unmark r ((inoBlk r i j).toNat-1)) (blkAddr i j) 0#32)
  split
  · exact NoAllocation.refl _
  · have := (inoBlk r i j).isLt
    exact (noAlloc_unmark r (by omega)).trans (noAlloc_above _ _ (by omega) (by omega))

theorem noAlloc_walk (r : Ram) {i : Nat} (hi : i < 2^32) (n : Nat) (hn : n ≤ 2048) :
    NoAllocation r (walk r i n) := by
  induction n with
  | zero => exact NoAllocation.refl _
  | succ n ih =>
    rw [walk]
    exact (ih (by omega)).trans (noAlloc_clearEntry _ hi (by omega))

theorem noAlloc_clearSlot (m : Ram) {i : Nat} (hi : i < 2^32) : NoAllocation m (clearSlot m i) := by
  have b0 := inodeAddr_big hi
  have b8 : (inodeAddr i + 8).toNat = 0x222ae0 + 8296 * i + 8 := inodeField_big hi (by decide)
  have b16 : (inodeAddr i + 16).toNat = 0x222ae0 + 8296 * i + 16 := inodeField_big hi (by decide)
  have b40 : (inodeAddr i + 40).toNat = 0x222ae0 + 8296 * i + 40 := inodeField_big hi (by decide)
  unfold clearSlot
  refine (((noAlloc_above _ _ ?_ ?_).trans (noAlloc_above _ _ ?_ ?_)).trans
    (noAlloc_above _ _ ?_ ?_)).trans (noAlloc_above _ _ ?_ ?_) <;> omega

theorem noAlloc_inodeOutput (m : Ram) {s bp : Addr} {i : Nat} (hi : i < 2^32) (st : Stack s) :
    NoAllocation m (Inode.output m s bp i) := by
  have prev := st.prev
  have b := st
  unfold Stack at b
  have h0 : NoAllocation m (saved m s bp) := noAlloc_above m bp (by omega) (by omega)
  unfold Inode.output
  dsimp only
  split
  · exact h0.trans ((noAlloc_walk _ hi 2048 (by omega)).trans (noAlloc_clearSlot _ hi))
  · exact h0

theorem noAlloc_inodeMemory (m : Ram) {s bp : Addr} {i : Nat} (hi : i < 2^32) (st : Room s 16) :
    NoAllocation m (inodeMemory m s bp i) := by
  unfold inodeMemory inodeEntry decInode
  have dec : NoAllocation m (memStore m (inodeRefs i) (memLoad m (inodeRefs i) 32 - 1)) := by
    have hr : (inodeRefs i).toNat = 0x222b00 + 0x2068 * i := addr_nat (by omega)
    exact noAlloc_above _ _ (by omega) (by omega)
  exact (dec.trans (noAlloc_stack st (by decide) _ _)).trans
    (noAlloc_inodeOutput _ hi ((Room.next (n := 8) st).inode (by decide)))

theorem pipeField_big {p off : Nat} (hp : p < 2^32) (ho : off < 0x1018) :
    (pipeField p off).toNat = 0x212960 + 0x1018 * p + off := by
  have e : pipeField p off = BitVec.ofNat 64 0x212960 + BitVec.ofNat 64 (0x1018 * p + off) := rfl
  have base : (BitVec.ofNat 64 0x212960 : Addr).toNat = 0x212960 := addr_nat (by omega)
  rw [e,addr_sum _ _ (by rw [base]; omega),base]
  omega

theorem noAlloc_pipeMemory (m : Ram) {p off : Nat} (hp : p < 2^32) (which : off = 4 ∨ off = 8) :
    NoAllocation m (pipeMemory m p off) := by
  by_cases small : p < 16
  · exact NoAllocation.pipe m ⟨p,small⟩ which
  have a0 := pipeField_big (off := 0) hp (by decide)
  have a12 := pipeField_big (off := 12) hp (by decide)
  have ao := pipeField_big (off := off) hp (by omega)
  have dec : NoAllocation m (reduce m p off) := by
    unfold reduce
    exact noAlloc_above _ _ (by omega) (by omega)
  simp only [pipeMemory]
  split
  · unfold reset
    exact (dec.trans (noAlloc_above _ _ (by omega) (by omega))).trans
      (noAlloc_above _ _ (by omega) (by omega))
  · exact dec

theorem noAlloc_releaseMemory (m : Ram) {s bp : Addr} {v o : BitVec 32} (st : Room s 16) :
    NoAllocation m (releaseMemory m s bp v o) := by
  have := o.isLt
  unfold releaseMemory
  split
  · exact noAlloc_pipeMemory m (by omega) (.inl rfl)
  split
  · exact noAlloc_pipeMemory m (by omega) (.inr rfl)
  · exact noAlloc_inodeMemory m (by omega) st

theorem noAlloc_decremented (m : Ram) (j : Fin 128) : NoAllocation m (decremented m j) := by
  have := fileField_toNat (i := j.val) (off := 0) (by omega)
  unfold decremented
  exact noAlloc_below _ _ (by omega)

theorem noAlloc_untag (m : Ram) (j : Fin 128) : NoAllocation m (untag m j) := by
  have := fileField_toNat (i := j.val) (off := 4) (by omega)
  unfold untag
  exact noAlloc_below _ _ (by omega)

theorem noAlloc_putMemory (m : Ram) {s bp bx : Addr} {j : Fin 128} (st : Room s 40) :
    NoAllocation m (putMemory m s bp bx j) := by
  have t := Room.next (n := 32) st
  have u := Room.next (n := 24) t
  unfold putMemory
  split
  · have hp : NoAllocation m (pushed m s bp bx j) := by
      unfold pushed save3
      exact (((noAlloc_decremented m j).trans (noAlloc_stack st (by decide) _ _)).trans
        (noAlloc_stack t (by decide) _ _)).trans (noAlloc_stack u (by decide) _ _)
    exact (hp.trans (noAlloc_releaseMemory _ st.after3)).trans (noAlloc_untag _ j)
  · exact noAlloc_decremented m j

theorem noAlloc_clear (m : Ram) (i : Fin 16) (d : Fin 32) : NoAllocation m (clear m i d) := by
  have a := fd_nat i d
  have b : (fdAddr lm i d + 2).toNat = 0x20d210 + 912 * i.val + 776 + 4 * d.val + 2 := fd_nat2 i d
  unfold clear
  dsimp only
  exact (noAlloc_below _ _ (by omega)).trans (noAlloc_below _ _ (by omega))

theorem noAlloc_cellMemory (m : Ram) {execOnly : Bool} {s bp : Addr} {i : Fin 16} {d : Fin 32}
    (st : Room s 48) : NoAllocation m (cellMemory m execOnly s bp i d) := by
  unfold cellMemory
  split
  · exact NoAllocation.refl _
  split
  · exact noAlloc_clear m i d
  · unfold putEntry
    exact ((noAlloc_clear m i d).trans (noAlloc_stack st (by decide) _ _)).trans
      (noAlloc_putMemory _ (Room.next (n := 40) st))

theorem noAlloc_sweep (m : Ram) {execOnly : Bool} {s bp : Addr} {i : Fin 16} (st : Room s 48)
    {k l : Nat} (h : k ≤ l) :
    NoAllocation (sweepMemory m execOnly s bp i k) (sweepMemory m execOnly s bp i l) := by
  induction l with
  | zero =>
    have : k = 0 := by omega
    subst this
    exact NoAllocation.refl _
  | succ l ih =>
    by_cases eq : k = l+1
    · subst eq
      exact NoAllocation.refl _
    refine (ih (by omega)).trans ?_
    rw [sweepMemory]
    split
    · exact noAlloc_cellMemory _ st
    · exact NoAllocation.refl _

end Kernel.Proofs.Direct.SlotModel.FsRecovery.Close
