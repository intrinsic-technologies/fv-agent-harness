import Kernel.Proofs.ProcessFilesRemoveDelta
import Kernel.Proofs.ProcessFilesPermissions
import Kernel.Proofs.ProcessPathSemantics

namespace Kernel.Proofs.Direct.ProcessFiles
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open ProcessView.Files
open Kernel.Proofs.KernelObjects.Ramfs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {m n : Ram} {j : Nat} {u : Inode} {path : Path}

theorem Removed.backName {a : List UInt8} (keep : Fields m n u.val)
    (h : nameAt n u a) : nameAt m u a := by
  have same (k : Nat) (hk : k ≤ 60) :
      ramReadByte n (inode u + BitVec.ofNat 64 (40+k)) =
        ramReadByte m (inode u + BitVec.ofNat 64 (40+k)) := by
    have eq := keep (40+k) 8 (by omega)
    have read (r : Ram) := storedByte_memLoad r (inodeAddr u.val + BitVec.ofNat 64 (40+k))
      (n := 8) 0 (by decide)
    have x := read m
    have y := read n
    rw [eq,BitVec.add_zero] at x
    rw [BitVec.add_zero] at y
    exact y.symm.trans x
  refine ⟨h.1,h.2.1,(same _ h.1).symm.trans h.2.2.1,?_⟩
  intro k hk
  exact (same _ (Nat.le_trans (Nat.le_of_lt hk) h.1)).symm.trans (h.2.2.2 k hk)

theorem Removed.back (rm : Removed m n j) (lo : 4 ≤ j)
    (look : AtPath n path u) : AtPath m path u ∧ j ≠ u.val := by
  induction look with
  | root => exact ⟨.root,by change j ≠ 0; omega⟩
  | @child path p u a _ dir nz gen link par bytes ih =>
    have ne : j ≠ u.val := by
      intro eq
      have gone := rm.gone
      rw [eq] at gone
      rcases gone with gone | gone
      · exact gen ((generation_read n u).trans gone)
      have one : inoNlink n u.val = 1 :=
        (nlink_read n u).symm.trans (congrArg UInt32.toBitVec link)
      exact absurd (gone.symm.trans one) (by decide)
    have child := rm.other u.val u.isLt ne
    have above := rm.other p.val p.isLt ih.2
    refine ⟨.child ih.1 ?_ nz ?_ ?_ ?_ (Removed.backName child bytes),ne⟩
    · have modeEq : inoMode m p.val = inoMode n p.val := above 16 32 (by decide)
      rw [mode_read,modeEq]
      rw [mode_read] at dir
      exact dir
    · rw [generation_read,child.id]
      rw [generation_read] at gen
      exact gen
    · exact UInt32.toBitVec_inj.mp ((nlink_read m u).trans
        (child.links.trans ((nlink_read n u).symm.trans (congrArg UInt32.toBitVec link))))
    · have parentEq : inoParent m u.val = inoParent n u.val := child 24 32 (by decide)
      rw [parent_read,parentEq]
      rw [parent_read] at par
      exact par

theorem Removed.missing (rm : Removed m n u.val) (lo : 4 ≤ u.val)
    (uniq : ProcessPath.Unique) (siblings : ProcessPath.Siblings m)
    (old : AtPath m path u) : ¬ ∃ v, AtPath n path v := by
  rintro ⟨v,look⟩
  obtain ⟨back,ne⟩ := rm.back lo look
  exact ne (congrArg Fin.val (uniq siblings old back))

end Kernel.Proofs.Direct.ProcessFiles
