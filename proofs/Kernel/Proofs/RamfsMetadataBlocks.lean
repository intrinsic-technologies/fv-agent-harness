import Kernel.Proofs.RamfsState
import Kernel.Proofs.FsRunDirectory

namespace Kernel.Proofs.Direct.Ramfs
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees
open Kernel.Proofs.KernelObjects.Ramfs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 360000

variable {m : Ram} {len : Nat}

private theorem restRead (h : Installed len m) {a bits : Nat}
    (lo : 0x22ac80 ≤ a) (hi : a + bits / 8 ≤ 0x4292e0) (whole : bits % 8 = 0) :
    memLoad m (BitVec.ofNat 64 a) bits = 0 := by
  have read := (Allocation.zero_field (width := bits) (offset := a-0x22ac80) h.rest
    (by omega)).ram whole
  rw [Nat.add_sub_of_le lo] at read
  exact read

theorem Installed.unused (h : Installed len m) {i : Nat} (lo : 4 ≤ i) (hi : i < 256) :
    inoId m i = 0 ∧ inoParent m i = 0 ∧ inoSize m i = 0 ∧
      ∀ j < 2048, inoBlk m i j = 0 := by
  refine ⟨restRead h (by omega) (by omega) (by decide),?_,?_,?_⟩
  · change memLoad m (BitVec.ofNat 64 (0x222ae0+8296*i) + BitVec.ofNat 64 24) 32 = 0
    rw [← BitVec.ofNat_add]
    exact restRead h (by omega) (by omega) (by decide)
  · change memLoad m (BitVec.ofNat 64 (0x222ae0+8296*i) + BitVec.ofNat 64 8) 64 = 0
    rw [← BitVec.ofNat_add]
    exact restRead h (by omega) (by omega) (by decide)
  · intro j hj
    unfold inoBlk blkAddr
    exact restRead h (by omega) (by omega) (by decide)

theorem Installed.holes (h : Installed len m) (i j : Nat) (hi : i < 256)
    (other : i ≠ 2) (hj : j < 2048) : inoBlk m i j = 0 := by
  rcases (show i = 0 ∨ i = 1 ∨ i = 3 ∨ 4 ≤ i by omega) with rfl | rfl | rfl | lo
  · exact h.root.ptr j hj
  · exact h.secret.ptr j hj
  · exact h.work.ptr j hj
  · exact (h.unused lo hi).2.2.2 j hj

theorem Installed.keyBlock (h : Installed len m) (j : Nat) (hj : j < 2048) :
    inoBlk m 2 j = if j < (len+4095)/4096 then BitVec.ofNat 32 (j+1) else 0 := by
  have read := h.maps.read_ptr j hj
  rw [Allocation.pointer_addr] at read
  exact read.trans (by split <;> rfl)

theorem WorkNode.parent (h : WorkNode m) : inoParent m 3 = 0 :=
  SecretNode.dword h.links 0 0 (by decide) (by decide +kernel)

theorem Installed.filesystem (h : Installed len m) (limit : len ≤ 0x800000) :
    RamfsInv FsRun.poolWords m := by
  refine ⟨?_,?_,?_,.inl ?_⟩
  · intro i hi
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ 4 ≤ i by omega) with
      rfl | rfl | rfl | rfl | lo
    · rw [show inoParent m 0 = 0 from h.root.parent]; decide
    · rw [show inoParent m 1 = 0 from h.secret.parent]; decide
    · rw [show inoParent m 2 = 1 from h.key.parent]; decide
    · rw [h.work.parent]; decide
    · rw [(h.unused lo hi).2.1]; decide
  · intro i hi
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ 4 ≤ i by omega) with
      rfl | rfl | rfl | rfl | lo
    · rw [show inoSize m 0 = 0 from h.root.size]; decide
    · rw [show inoSize m 1 = 0 from h.secret.size]; decide
    · rw [show inoSize m 2 = bump len from h.size,
        show (bump len).toNat = len from addr_nat (by omega)]
      exact limit
    · rw [show inoSize m 3 = 0 from h.work.size]; decide
    · rw [(h.unused lo hi).2.2.1]; decide
  · intro i j hi hj
    by_cases key : i = 2
    · subst i
      have ptr := h.maps.ptr_nat hj
      rw [Allocation.pointer_addr] at ptr
      change (memLoad m (bump (0x226c18+4*j)) 32).toNat ≤ _
      rw [ptr,FsRun.pool_size.2.1]
      split <;> omega
    · rw [h.holes i j hi key hj]
      decide
  · rw [show blkHint m = 0 from h.hint]
    decide

end Kernel.Proofs.Direct.Ramfs
