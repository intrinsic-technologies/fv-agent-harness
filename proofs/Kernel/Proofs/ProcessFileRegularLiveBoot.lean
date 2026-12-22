import Kernel.Proofs.ProcessFileRegularParentSpec
import Kernel.Proofs.ProcessFileRegularCountMode
import Kernel.Proofs.ProcessFilesDomainBoot

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles.Regular.Holders
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.KernelObjects.Ramfs
open ProcessView.Files (Inode)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

omit [Kernel.Proofs.NetworkConfig] in
theorem rootLinked {m : Ram} (h : Initial m) : inoNlink m 0 ≠ 0 := by
  obtain ⟨_,r,init,fr⟩ := h.origin
  have cell : Inside (fun p => InitialBytes p ∧
      ∀ q : Nat, q < 256 → ¬ Window (q * 8296 + 0x222b00) 4 p) 0x222afc 4 := by
    refine ⟨by decide,by decide,?_⟩
    intro p lo hi
    simp only [BitVec.reduceToNat] at lo hi
    constructor
    · unfold InitialBytes Window
      omega
    intro q _
    unfold Window
    omega
  have one : inoNlink m 0 = 1 := (fr.load (n := 32) cell).trans
    (Ramfs.SecretNode.dword init.root.links 4 1 (by decide) (by decide +kernel))
  rw [one]
  decide

omit [Kernel.Proofs.NetworkConfig] in
private theorem initialParents {w : InitialWorld} {m : Ram} (h : Initial m) (old : both m)
    (rt : FsRun.RuntimeTables w m) : Parents m := by
  have root : LiveDir m 0 := by
    refine ⟨old.1.1,?_⟩
    change inoMode m 0 &&& 0xf000 = 0x4000
    rw [rt.boot.key.root_mode]
    decide
  have self := (h.domain rt.boot.key).links.root
  have linked := rootLinked h
  have dirs (u : Inode) (tag : DirTag m u) : inoId m u.val ≠ 0 ∧ inoParent m u.val = 0 := by
    unfold DirTag at tag
    have small : u.val < 4 := by
      apply Nat.lt_of_not_ge
      intro ge
      have empty := old.2 u ge (h.free _ ge u.isLt)
      exact absurd (empty.symm.trans tag) (by decide)
    rcases (show u.val = 0 ∨ u.val = 1 ∨ u.val = 2 ∨ u.val = 3 by omega) with eq | eq | eq | eq
    · rw [eq]
      exact ⟨old.1.1,self⟩
    · rw [eq,rt.boot.key.dir_id]
      exact ⟨by decide,rt.boot.key.dir_parent⟩
    · rw [eq,rt.boot.key.key_mode] at tag
      exact absurd tag (by decide)
    · rw [eq,rt.dir.id]
      exact ⟨by decide,h.workParent⟩
  refine ⟨root,linked,self,fun u tag => (dirs u tag).1,?_,fun u tag _ => (dirs u tag).2⟩
  intro u tag
  exact ⟨0,by rw [(dirs u tag).2]; rfl,root,linked⟩

theorem startParents : AtStart Parents := by
  intro w e sig b j boot first
  rcases (ProcessBoundary.family.work.physical.user boot first.covered first.1).hit with
    ⟨_,_,src⟩ | ⟨priv,_,_⟩
  · exact initialParents (checkedFirst boot first) (firstBoth boot first) src.resources.tables
  · exact absurd (priv.symm.trans first.1) (by decide)

end Kernel.Proofs.Direct.ProcessFiles.Regular.Holders
