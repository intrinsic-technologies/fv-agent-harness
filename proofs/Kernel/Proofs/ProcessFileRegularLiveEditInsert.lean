import Kernel.Proofs.ProcessFileRegularParentSpec
import Kernel.Proofs.ProcessFilesMkdirTables
import Kernel.Proofs.ProcessFilesMkdirLabel

namespace Kernel.Proofs.Direct.ProcessFiles.Regular.Holders
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Proofs.KernelObjects.Ramfs
open ProcessView.Files (Inode)
open SlotModel.FsRun.Paths
open SlotModel.FsRun.Paths.VisitMkdir.Signed (CreatedFrom)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

theorem mkdirLinked {i : Fin 16} {rs : ProcessRun.Regs} {m : Ram} {z : View}
    (source : CreatedFrom i rs z m) {u : Inode}
    (dest : u.val = (memLoad z.ram 0x123fedc 32).toNat) :
    inoNlink m u.val ≠ 0 := by
  obtain ⟨d,hd,word,link,_,_,rfl⟩ := source
  rw [word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at dest
  have := inodeAddr_bounds hd
  have offset : (inodeAddr d + 28).toNat = (inodeAddr d).toNat + 28 :=
    fieldAddr_toNat hd (c := 28) (by decide)
  rw [dest]
  unfold inoNlink modeRam uidRam
  rw [read_past _ _ _ _ _ (by unfold Separate; simp only [BitVec.reduceToNat]; omega),
      read_past _ _ _ _ _ (by unfold Separate; simp only [BitVec.reduceToNat]; omega)]
  exact link

theorem mkdirInserted {m n : Ram} {j : Nat} {d : Inode}
    (old : Parents m) (made : DirectoryMade m n j)
    (assigned : inoId n j ≠ 0) (linked : inoNlink n j = 1)
    (tag : DirTag m d) (used : inoNlink m d.val ≠ 0)
    (dest : (inoParent n j).toNat = d.val) : Parents n := by
  have keep (u : Inode) (dir : DirTag m u) : Fields m n u.val := by
    apply made.keep u.isLt
    intro eq
    exact old.active u dir (by rw [eq,made.free])
  have same (u : Inode) (f : Fields m n u.val) : DirTag m u ↔ DirTag n u := by
    have mode : inoMode m u.val = inoMode n u.val := f 16 32 (by decide)
    unfold DirTag
    rw [mode]
  have live (u : Inode) (dir : DirTag m u) : LiveDir n u := by
    have f := keep u dir
    exact ⟨fun zero => old.active u dir (f.id.trans zero),(same u f).mp dir⟩
  have root := keep 0 old.root.2
  refine ⟨live 0 old.root.2,fun zero => old.linked (root.links.trans zero),
    (root 24 32 (by decide)).symm.trans old.self,?_,?_,?_⟩
  · intro u h
    by_cases eq : u.val = j
    · rw [eq]
      exact assigned
    have f := made.keep u.isLt eq
    exact fun zero => old.active u ((same u f).mpr h) (f.id.trans zero)
  · intro u h
    by_cases eq : u.val = j
    · rw [eq]
      exact ⟨d,dest,live d tag,fun zero => used ((keep d tag).links.trans zero)⟩
    have f := made.keep u.isLt eq
    obtain ⟨p,up,parent,link⟩ := old.up u ((same u f).mpr h)
    have toParent : inoParent m u.val = inoParent n u.val := f 24 32 (by decide)
    exact ⟨p,by rw [← toParent,up],live p parent.2,
      fun zero => link ((keep p parent.2).links.trans zero)⟩
  intro u h zero
  have ne : u.val ≠ j := by
    intro eq
    rw [eq,linked] at zero
    contradiction
  have f := made.keep u.isLt ne
  exact (f 24 32 (by decide)).symm.trans
    (old.detached u ((same u f).mpr h) (f.links.trans zero))

end Kernel.Proofs.Direct.ProcessFiles.Regular.Holders
