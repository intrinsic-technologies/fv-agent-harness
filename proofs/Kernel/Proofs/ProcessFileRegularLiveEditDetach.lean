import Kernel.Proofs.ProcessFileRegularParentSpec

namespace Kernel.Proofs.Direct.ProcessFiles.Regular.Holders
open X86 X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Proofs.KernelObjects.Ramfs
open ProcessView.Files (Inode)
set_option autoImplicit false

theorem noDirectoryChild {m : Ram} {j : Inode}
    (old : Parents m) (nonroot : j ≠ 0)
    (empty : ∀ u : Inode, u ≠ 0 → DirTag m u → inoId m u.val ≠ 0 →
      inoNlink m u.val ≠ 0 → (inoParent m u.val).toNat ≠ j.val) :
    ∀ u : Inode, DirTag m u → (inoParent m u.val).toNat ≠ j.val := by
  have nz : j.val ≠ 0 := fun h => nonroot (Fin.ext h)
  intro u tag
  by_cases root : u = 0
  · subst u
    change (inoParent m 0).toNat ≠ j.val
    rw [old.self]
    exact Ne.symm nz
  by_cases linked : inoNlink m u.val = 0
  · rw [old.detached u tag linked]
    exact Ne.symm nz
  exact empty u root tag (old.active u tag) linked

theorem detachParents {m n : Ram} {j : Inode}
    (old : Parents m) (nonroot : j ≠ 0)
    (empty : ∀ u : Inode, u ≠ 0 → DirTag m u → inoId m u.val ≠ 0 →
      inoNlink m u.val ≠ 0 → (inoParent m u.val).toNat ≠ j.val)
    (ids : ∀ u : Inode, inoId n u.val = inoId m u.val)
    (tags : ∀ u : Inode, DirTag n u ↔ DirTag m u)
    (up : ∀ u : Inode, u ≠ j → inoParent n u.val = inoParent m u.val)
    (links : ∀ u : Inode, u ≠ j → inoNlink n u.val = inoNlink m u.val)
    (rooted : inoParent n j.val = 0) (_gone : inoNlink n j.val = 0) :
    Parents n := by
  have live : ∀ p : Inode, LiveDir m p → LiveDir n p := by
    intro p hp
    exact ⟨fun h => hp.1 ((ids p).symm.trans h), (tags p).mpr hp.2⟩
  have root := live 0 old.root
  have keep : inoNlink n 0 ≠ 0 :=
    fun h => old.linked ((links 0 (Ne.symm nonroot)).symm.trans h)
  refine ⟨root, keep, (up 0 (Ne.symm nonroot)).trans old.self, ?_, ?_, ?_⟩
  · intro u tag
    exact fun h => old.active u ((tags u).mp tag) ((ids u).symm.trans h)
  · intro u tag
    by_cases eq : u = j
    · subst u
      exact ⟨0, by rw [rooted]; rfl, root, keep⟩
    have before := (tags u).mp tag
    obtain ⟨p, dest, dir, kept⟩ := old.up u before
    have apart : p ≠ j := by
      intro same
      subst p
      exact noDirectoryChild old nonroot empty u before dest
    refine ⟨p, ?_, live p dir, fun h => kept ((links p apart).symm.trans h)⟩
    rw [up u eq]
    exact dest
  · intro u tag zero
    by_cases eq : u = j
    · subst u
      exact rooted
    exact (up u eq).trans (old.detached u ((tags u).mp tag) ((links u eq).symm.trans zero))

end Kernel.Proofs.Direct.ProcessFiles.Regular.Holders
