import Kernel.Proofs.ProcessFilesRenameFields
import Kernel.Proofs.ProcessFilesRenameAncestor
import Kernel.Proofs.ProcessFilesPermissions
import Kernel.Proofs.ProcessPathSemanticsUnique

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Rename.Trace
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees.ProcessView.Files
open Kernel.Proofs.KernelObjects.Ramfs
open ProcessFiles (Fields mode_read parent_read)
open Paths.Remove (Kind)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 550000

variable {m n r : Ram} {o t d c : Nat} {p u : Inode} {path : Path} {name : List UInt8}

private theorem carry (f : Fields m n u.val) (prior : AtPath n path p)
    (dir : mode n p &&& 0o170000 = 0o40000) (nz : u ≠ 0)
    (gen : generation m u ≠ 0) (link : ramReadU32 m (inode u + 28) = 1)
    (up : parent m u = p.val) (label : nameAt m u name) :
    AtPath n (path ++ [name]) u :=
  .child prior dir nz (fun eq => gen (f.gen.trans eq))
    ((f.dword 28 (by decide)).symm.trans link) (f.parentEq.symm.trans up) (f.name label)

theorem carryPath (fr : Frame (Window 0x222ae0 0x206800) m n)
    (h : AtPath m path u) : AtPath n path u := by
  induction h with
  | root => exact .root
  | @child _ p u _ _ dir nz gen link up label ih =>
    exact carry (Fields.table fr u.isLt) ih
      (by rw [← (Fields.table fr p.isLt).perm]; exact dir) nz gen link up label

theorem AvoidsSource.next (h : AvoidsSource m o c) (nz : c ≠ 0) :
    o ≠ c ∧ AvoidsSource m o (inoParent m c).toNat := by
  cases h with
  | root => exact (nz rfl).elim
  | step _ ne rest => exact ⟨Ne.symm ne,rest⟩

private theorem descend (fr : Frame (Window 0x222ae0 0x206800) r m)
    (nz : u ≠ 0) (up : parent r u = p.val) (dir : mode r u &&& 0o170000 = 0o40000)
    (check : Kind.wrong .rmdir m o = true ∨ AvoidsSource m o u.val) :
    o ≠ u.val ∧ (Kind.wrong .rmdir m o = true ∨ AvoidsSource m o p.val) := by
  have f := Fields.table fr u.isLt
  rcases check with wrong | safe
  · refine ⟨?_,.inl wrong⟩
    rintro rfl
    rw [f.perm,mode_read] at dir
    have eq : 0xf000 &&& inoMode m u.val = 0x4000 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.and_comm,BitVec.toNat_and]
      exact dir
    simp [Kind.wrong] at wrong
    exact wrong eq
  obtain ⟨ne,next⟩ := safe.next (fun eq => nz (Fin.ext eq))
  rw [f.parentEq,parent_read] at up
  exact ⟨ne,.inr (up ▸ next)⟩

private def Longer (m : Ram) (t : Nat) (path : Path) : Prop :=
  ∀ v : Inode, v.val = t → ∃ other, AtPath m other v ∧ path.length < other.length

private theorem preserveDir (fr : Frame (Window 0x222ae0 0x206800) r m)
    (edit : Edited m o t d n) (lo : 4 ≤ o) (ho : o < 256) (hd : d < 256)
    (base : AtPath r path p) (dir : mode r p &&& 0o170000 = 0o40000)
    (check : Kind.wrong .rmdir m o = true ∨ AvoidsSource m o p.val)
    (later : Longer r t path) :
    AtPath n path p ∧ mode n p &&& 0o170000 = 0o40000 := by
  have other (v : Inode) (a : o ≠ v.val) (b : t ≠ v.val) : Fields r n v.val :=
    fun off bits fit => (Fields.table fr v.isLt off bits fit).trans
      (edit.other lo ho hd v.isLt a b off bits fit)
  have away {base : Path} {v : Inode} (look : AtPath r base v) (longer : Longer r t base) :
      t ≠ v.val := by
    intro eq
    obtain ⟨q,hit,lt⟩ := longer v eq.symm
    rw [ProcessPath.samePath look hit] at lt
    exact Nat.lt_irrefl _ lt
  induction base with
  | root =>
    have keep := other 0 (by change o ≠ 0; omega) (away .root later)
    exact ⟨.root,by rw [← keep.perm]; exact dir⟩
  | @child path p u a prior md nz gen link up label ih =>
    obtain ⟨ne,above⟩ := descend fr nz up dir check
    have keep := other u ne (away (.child prior md nz gen link up label) later)
    have short : Longer r t path := by
      intro v eq
      obtain ⟨q,hit,lt⟩ := later v eq
      simp only [List.length_append,List.length_cons,List.length_nil] at lt
      exact ⟨q,hit,by omega⟩
    obtain ⟨before,perm⟩ := ih md above short
    exact ⟨carry keep before perm nz gen link up label,by rw [← keep.perm]; exact dir⟩

private theorem occupied (look : AtPath m path u) (nz : u ≠ 0) :
    generation m u ≠ 0 ∧ ramReadU32 m (inode u + 28) = 1 := by
  cases look with
  | root => exact (nz rfl).elim
  | child _ _ _ gen link => exact ⟨gen,link⟩

theorem CheckedEdit.destination {src : Path}
    (edit : CheckedEdit m u.val t p.val n) (lo : 4 ≤ u.val) (ne : t ≠ u.val)
    (fr : Frame (Window 0x222ae0 0x206800) r m)
    (old : AtPath r src u) (base : AtPath r path p)
    (dir : mode r p &&& 0o170000 = 0o40000) (nm : ProcessPath.Name m 0x629540 name)
    (target : ∀ v : Inode, v.val = t → AtPath r (path ++ [name]) v) :
    AtPath n (path ++ [name]) u ∧ generation r u = generation n u := by
  have later : Longer r t path :=
    fun v eq => ⟨path ++ [name],target v eq,by simp⟩
  obtain ⟨prior,perm⟩ := preserveDir fr edit.2 lo u.isLt p.isLt base dir edit.1 later
  have nz : u ≠ 0 := by
    intro eq
    have zero : u.val = 0 := congrArg Fin.val eq
    omega
  obtain ⟨live,count⟩ := occupied old nz
  obtain ⟨gen,links,up⟩ := edit.2.source ne p.isLt
  have f := Fields.table fr u.isLt
  have id := f.gen.trans gen
  have one := (f.dword 28 (by decide)).trans links
  exact ⟨.child prior perm nz (fun zero => live (id.trans zero))
    (one.symm.trans count) up (edit.2.nameWritten u.isLt nm),id⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.Rename.Trace
