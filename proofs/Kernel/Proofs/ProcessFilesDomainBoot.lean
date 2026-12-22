import Kernel.Proofs.ProcessFilesDomain
import Kernel.Proofs.ProcessFilesBoot
import Kernel.Proofs.ProcessFileRegularState

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.KernelObjects.Ramfs
open ProcessView.Files (Inode generation nameAt)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {m : Ram} {w : InitialWorld} {u : Inode}

omit [Kernel.Proofs.NetworkConfig] in
private theorem bootIndex (h : Initial m) (nr : u ≠ 0) (nz : inoId m u.val ≠ 0) :
    u = 1 ∨ u = 2 ∨ u = 3 := by
  have small : u.val < 4 := Nat.lt_of_not_ge fun ge => nz (h.free _ ge u.isLt)
  have pos : u.val ≠ 0 := fun z => nr (Fin.ext z)
  rcases (show u.val = 1 ∨ u.val = 2 ∨ u.val = 3 by omega) with one | two | three
  · exact .inl (Fin.ext one)
  · exact .inr (.inl (Fin.ext two))
  · exact .inr (.inr (Fin.ext three))

omit [Kernel.Proofs.NetworkConfig] in
private theorem bootLinks (h : Initial m) (key : FsRun.Protected w m) :
    ProcessPath.Links m := by
  obtain ⟨_,r,init,fr⟩ := h.origin
  have root : Inside (fun p => InitialBytes p ∧
      ∀ q : Nat, q < 256 → ¬ Window (q * 8296 + 0x222b00) 4 p) 0x222af8 4 := by
    refine ⟨by decide,by decide,?_⟩
    intro p lo hi
    simp only [BitVec.reduceToNat] at lo hi
    constructor
    · unfold InitialBytes Window
      omega
    intro q _
    unfold Window
    omega
  have work : Inside (fun p => InitialBytes p ∧
      ∀ q : Nat, q < 256 → ¬ Window (q * 8296 + 0x222b00) 4 p) 0x228c34 4 := by
    refine ⟨by decide,by decide,?_⟩
    intro p lo hi
    simp only [BitVec.reduceToNat] at lo hi
    constructor
    · unfold InitialBytes Window
      omega
    intro q _
    unfold Window
    by_cases hq : q < 3 <;> omega
  refine ⟨(fr.load (n := 32) root).trans init.root.parent,?_⟩
  intro v nr nz _
  rcases bootIndex h nr nz with rfl | rfl | rfl
  · exact key.dir_nlink
  · exact key.key_nlink
  · exact (fr.load (n := 32) work).trans
      (Ramfs.SecretNode.dword init.work.links 4 1 (by decide) (by decide +kernel))

private def bootName (v : Inode) : List UInt8 :=
  if v = 1 then [115,101,99,114,101,116]
  else if v = 2 then [97,112,105,95,116,111,107,101,110]
  else [119,111,114,107]

omit [Kernel.Proofs.NetworkConfig] in
private theorem bootNameAt (h : Initial m) (key : FsRun.Protected w m)
    (nr : u ≠ 0) (nz : generation m u ≠ 0) : nameAt m u (bootName u) := by
  rw [generation_read] at nz
  rcases bootIndex h nr nz with rfl | rfl | rfl
  · exact packedName (bootName 1) (by decide) (by decide) 0x00746572636573 (by decide) key.dir_name
  · exact packedName (bootName 2) (by decide) (by decide) 0x006e656b6f745f697061
      (by decide) key.key_name
  · exact packedName (bootName 3) (by decide) (by decide) 0x006b726f77 (by decide) h.workName

omit [Kernel.Proofs.NetworkConfig] in
theorem Initial.domain (h : Initial m) (key : FsRun.Protected w m) : Domain m := by
  refine ⟨bootLinks h key,?_,fun _ nr nz _ => ⟨_,bootNameAt h key nr nz⟩,?_⟩
  · intro a b name na nb ga gb _ _ _ ba bb
    have eq : bootName a = bootName b :=
      (nameUnique (bootNameAt h key na ga) ba).trans (nameUnique bb (bootNameAt h key nb gb))
    rw [generation_read] at ga gb
    have check : ∀ x y : Inode, (x = 1 ∨ x = 2 ∨ x = 3) →
        (y = 1 ∨ y = 2 ∨ y = 3) → bootName x = bootName y → x = y := by
      rintro x y (rfl | rfl | rfl) (rfl | rfl | rfl) <;> decide
    exact check a b (bootIndex h na ga) (bootIndex h nb gb) eq
  · rw [h.next]
    decide

theorem domainStart : Regular.AtStart Domain := by
  intro w e sig b j boot first
  rcases (ProcessBoundary.family.work.physical.user boot first.covered first.1).hit with
    ⟨_,_,src⟩ | ⟨priv,_,_⟩
  · exact (checkedFirst boot first).domain src.resources.tables.boot.key
  · exact absurd (priv.symm.trans first.1) (by decide)

end Kernel.Proofs.Direct.ProcessFiles
