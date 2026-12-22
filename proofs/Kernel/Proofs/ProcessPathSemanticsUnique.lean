import Kernel.Proofs.ProcessPathSemantics

namespace Kernel.Proofs.Direct.ProcessPath
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.PageTable
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView.Files
open Kernel.Proofs.KernelObjects.Ramfs
open SlotModel.FsRun
set_option autoImplicit false

variable {m : Ram} {path path' : Path} {u v : Inode}

theorem childAt {name : List UInt8} (h : AtPath m (path ++ [name]) u) :
    ∃ p : Inode, AtPath m path p ∧ mode m p &&& 0o170000 = 0o40000 ∧
      u ≠ 0 ∧ generation m u ≠ 0 ∧ ramReadU32 m (inode u + 28) = 1 ∧
      parent m u = p.val ∧ nameAt m u name := by
  generalize eq : path ++ [name] = full at h
  cases h with
  | root => simp at eq
  | child prior dir nz gen link up label =>
    obtain ⟨rfl,last⟩ := List.append_inj' eq rfl
    obtain ⟨rfl,_⟩ := List.cons.inj last
    exact ⟨_,prior,dir,nz,gen,link,up,label⟩

theorem unique : Unique := by
  intro m siblings path u v left right
  induction left generalizing v with
  | root =>
    generalize eq : ([] : Path) = full at right
    cases right with
    | root => rfl
    | child => simp at eq
  | @child path p u name prior dir nz gen link up label ih =>
    obtain ⟨q,other,_,vz,vg,vl,vp,vn⟩ := childAt right
    have same := ih other
    exact siblings u v name nz vz gen vg link vl
      (up.trans ((congrArg Fin.val same).trans vp.symm)) label vn

theorem samePath (left : AtPath m path u) (right : AtPath m path' u) : path = path' := by
  induction left generalizing path' with
  | root => exact (ProcessFiles.atRoot right rfl).symm
  | @child path p u name prior dir nz gen link up label ih =>
    cases right with
    | root => exact (nz rfl).elim
    | @child other q _ alt before _ _ _ _ parent' bytes =>
      have same : p = q := Fin.ext (up.symm.trans parent')
      subst q
      rw [ih before,ProcessFiles.nameUnique label bytes]

end Kernel.Proofs.Direct.ProcessPath
