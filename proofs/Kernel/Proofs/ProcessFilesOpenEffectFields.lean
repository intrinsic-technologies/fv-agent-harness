import Kernel.Proofs.ProcessFilesBirth
import Kernel.Proofs.ProcessFilesPaths
import Kernel.Proofs.ProcessFilesPermissions

namespace Kernel.Proofs.Direct.ProcessFiles.OpenResult
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees.ProcessView.Files
open Kernel.Proofs.KernelObjects.Ramfs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {m n r : Ram} {i : Nat} {u : Inode} {path : Path}

def Header (m n : Ram) (i : Nat) : Prop :=
  ∀ c bits : Nat, (c + bits / 8 ≤ 8 ∨ 16 ≤ c ∧ c + bits / 8 ≤ 32 ∨
    40 ≤ c ∧ c + bits / 8 ≤ 104) →
    memLoad m (inodeAddr i + BitVec.ofNat 64 c) bits =
      memLoad n (inodeAddr i + BitVec.ofNat 64 c) bits

def Rest (m n : Ram) (i : Nat) : Prop :=
  ∀ j, j < 256 → i ≠ j → Fields m n j

def Kept (m n : Ram) : Prop := ∀ i, i < 256 → Fields m n i

theorem join (f : Fields m n i) (g : Fields n r i) : Fields m r i :=
  fun c bits ok => (f c bits ok).trans (g c bits ok)

theorem Header.ofFields (f : Fields m n i) : Header m n i :=
  fun c bits ok => f c bits (by omega)

theorem Header.trans (f : Header m n i) (g : Header n r i) : Header m r i :=
  fun c bits ok => (f c bits ok).trans (g c bits ok)

theorem Header.id (f : Header m n i) : inoId m i = inoId n i := by
  have h := f 0 64 (by decide)
  rw [BitVec.add_zero] at h
  exact h

theorem Header.modeEq (f : Header m n u.val) : mode m u = mode n u := by
  have eq : inoMode m u.val = inoMode n u.val := f 16 32 (by decide)
  rw [mode_read,mode_read,eq]

theorem Header.ownerEq (f : Header m n u.val) : owner m u = owner n u := by
  have eq : inoUid m u.val = inoUid n u.val := f 20 32 (by decide)
  rw [owner_read,owner_read,eq]

theorem Header.parentEq (f : Header m n u.val) : parent m u = parent n u := by
  have eq : inoParent m u.val = inoParent n u.val := f 24 32 (by decide)
  rw [parent_read,parent_read,eq]

theorem Header.linkEq (f : Header m n u.val) :
    ramReadU32 m (inode u + 28) = ramReadU32 n (inode u + 28) := by
  have eq : inoNlink m u.val = inoNlink n u.val := f 28 32 (by decide)
  exact UInt32.toBitVec_inj.mp ((nlink_read m u).trans (eq.trans (nlink_read n u).symm))

theorem Header.name {a : List UInt8} (f : Header m n u.val)
    (h : nameAt m u a) : nameAt n u a := by
  have same (k : Nat) (hk : k ≤ 60) :
      ramReadByte n (inode u + BitVec.ofNat 64 (40+k)) =
        ramReadByte m (inode u + BitVec.ofNat 64 (40+k)) := by
    have eq := f (40+k) 8 (by omega)
    have read (r : Ram) := storedByte_memLoad r (inodeAddr u.val + BitVec.ofNat 64 (40+k))
      (n := 8) 0 (by decide)
    have x := read m
    have y := read n
    rw [eq,BitVec.add_zero] at x
    rw [BitVec.add_zero] at y
    exact y.symm.trans x
  refine ⟨h.1,h.2.1,(same _ h.1).trans h.2.2.1,?_⟩
  intro k hk
  exact (same _ (Nat.le_trans (Nat.le_of_lt hk) h.1)).trans (h.2.2.2 k hk)

theorem Rest.trans (f : Rest m n i) (g : Rest n r i) : Rest m r i :=
  fun j hj ne => join (f j hj ne) (g j hj ne)

theorem Kept.trans (f : Kept m n) (g : Kept n r) : Kept m r :=
  fun j hj => join (f j hj) (g j hj)

theorem Kept.rest (f : Kept m n) : Rest m n i := fun j hj _ => f j hj

theorem Kept.table (f : Frame (Window 0x222ae0 0x206800) m n) : Kept m n :=
  fun _ hi => Fields.table f hi

theorem forward (h : ∀ p : Inode, p = 0 ∨ generation m p ≠ 0 → Header m n p.val)
    (found : AtPath m path u) : AtPath n path u := by
  induction found with
  | root => exact .root
  | @child path p u a prev dir nz gen link par bytes ih =>
    have child := h u (.inr gen)
    have above := h p (by
      cases prev with
      | root => exact .inl rfl
      | child _ _ _ live _ _ _ => exact .inr live)
    refine .child ih (above.modeEq ▸ dir) nz ?_ (child.linkEq.symm.trans link)
      (child.parentEq.symm.trans par) (child.name bytes)
    rw [generation_read,← child.id,← generation_read]
    exact gen

theorem Rest.existing (f : Rest m n i) (g : Header m n i)
    (found : AtPath m path u) : AtPath n path u := by
  refine forward ?_ found
  intro v _
  by_cases eq : i = v.val
  · exact eq ▸ g
  exact .ofFields (f v.val v.isLt eq)

theorem Rest.creation (f : Rest m n i) (nz : i ≠ 0) (empty : inoId m i = 0)
    (found : AtPath m path u) : AtPath n path u := by
  refine forward ?_ found
  intro v ok
  apply Header.ofFields
  apply f v.val v.isLt
  intro eq
  rw [eq] at empty nz
  rcases ok with rfl | live
  · exact nz rfl
  exact live ((generation_read _ _).trans empty)

end Kernel.Proofs.Direct.ProcessFiles.OpenResult
