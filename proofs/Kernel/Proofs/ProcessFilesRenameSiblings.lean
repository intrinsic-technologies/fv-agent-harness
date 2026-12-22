import Kernel.Proofs.ProcessFilesRenameTarget
import Kernel.Proofs.ProcessFilesDomainInsert

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Rename.Trace
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees.ProcessView.Files
open Kernel.Proofs.KernelObjects.Ramfs
open ProcessFiles (Domain OldLink OtherLinks generation_read nlink_read)
open ProcessPath (Found)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {m n : Ram} {t d : Nat} {u : Inode} {label : List UInt8}

def OnlyTarget (m : Ram) (d t : Nat) (label : List UInt8) : Prop :=
  ∀ v : Inode, Found m d label v → t = v.val

private theorem one (dom : Domain m) {v : Inode} (h : Found m d label v) :
    ramReadU32 m (inode v + 28) = 1 := by
  obtain ⟨nz,live,count,_⟩ := h
  rw [generation_read] at live
  have used : inoNlink m v.val ≠ 0 :=
    fun eq => count (UInt32.toBitVec_inj.mp ((nlink_read m v).trans eq))
  exact UInt32.toBitVec_inj.mp ((nlink_read m v).trans (dom.links.single v nz live used))

theorem onlyFound (dom : Domain m) (hit : Found m d label u) : OnlyTarget m d u.val label := by
  intro v seen
  have eq := dom.siblings u v label hit.1 seen.1 hit.2.1 seen.2.1 (one dom hit) (one dom seen)
    (hit.2.2.2.1.trans seen.2.2.2.1.symm) hit.2.2.2.2 seen.2.2.2.2
  exact congrArg Fin.val eq

theorem Edited.domain (edit : Edited m u.val t d n) (lo : 4 ≤ u.val) (ne : t ≠ u.val)
    (hd : d < 256) (nm : ProcessPath.Name m 0x629540 label)
    (only : OnlyTarget m d t label) (dom : Domain m) : Domain n := by
  obtain ⟨low,count,away⟩ := edit.target lo u.isLt hd ne
  obtain ⟨id,links,up⟩ := edit.source ne hd
  have name : nameAt n u label := edit.nameWritten u.isLt nm
  have root := edit.other lo u.isLt hd (i := 0) (by decide) (by omega) (by omega)
  have old : OtherLinks m n u := by
    intro v diff _ live linked
    exact OldLink.ofFields
      (edit.other lo u.isLt hd v.isLt (fun eq => diff (Fin.ext eq.symm)) (away v live linked)) live
  have rootEq : inoParent m 0 = inoParent n 0 := root 24 32 (by decide)
  have fixed := rootEq.symm.trans dom.links.root
  have next : memLoad n 0x4292e0 64 ≠ 0 := by rw [count]; exact dom.next
  by_cases single : inoNlink n u.val = 1
  · refine dom.replace fixed next single name ?_ old
    intro v diff nz live linked same there
    have f := old v diff nz live linked
    exact away v live linked (only v ⟨nz,f.live,by rw [f.count]; exact linked,
      f.up.trans (same.trans up),(f.label _).mpr there⟩)
  refine dom.transport fixed next ?_
  intro v nz live linked
  by_cases same : v = u
  · subst v
    have active : inoId m u.val ≠ 0 := by rw [← generation_read,id]; exact live
    have busy : inoNlink m u.val ≠ 0 :=
      fun eq => linked (links.symm.trans (UInt32.toBitVec_inj.mp ((nlink_read m u).trans eq)))
    have kept : inoNlink m u.val = inoNlink n u.val :=
      (nlink_read m u).symm.trans ((congrArg UInt32.toBitVec links).trans (nlink_read n u))
    exact (single (kept.symm.trans (dom.links.single u nz active busy))).elim
  exact old v same nz live linked

end Kernel.Proofs.Direct.SlotModel.FsRun.Rename.Trace
