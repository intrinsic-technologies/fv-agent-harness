import Kernel.Proofs.ProcessFileRegularCountCreate
import Kernel.Proofs.ProcessFilesPermissions
import Kernel.Proofs.ProcessFilesFrame

namespace Kernel.Proofs.Direct.ProcessFiles.Regular.Holders
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.KernelObjects.Ramfs
open ProcessView.Files (Inode AtPath generation parent mode inode)
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open SlotModel.SysTransition (IssuedCall)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 750000

private theorem rootedChild {m : Ram} (domain : Domain m) {u p : Inode}
    (rooted : ∃ path, AtPath m path p) (directory : inoMode m p.val = 0x41ed)
    (nonroot : u ≠ 0) (live : inoId m u.val ≠ 0) (linked : inoNlink m u.val = 1)
    (up : (inoParent m u.val).toNat = p.val) :
    ∃ path, AtPath m path u := by
  obtain ⟨base,look⟩ := rooted
  have id : generation m u ≠ 0 := by rw [generation_read]; exact live
  have links : ramReadU32 m (inode u + 28) = 1 :=
    UInt32.toBitVec_inj.mp ((nlink_read m u).trans linked)
  obtain ⟨name,bytes⟩ := domain.named u nonroot id (by rw [links]; decide)
  exact ⟨base ++ [name],.child look (by rw [mode_read,directory]; decide)
    nonroot id links ((parent_read m u).trans up) bytes⟩

private theorem bootPath {w : InitialWorld} {m : Ram} (rt : FsRun.RuntimeTables w m)
    (domain : Domain m) (u : Inode) (small : u.val < 4) : ∃ path, AtPath m path u := by
  have root : ∃ path, AtPath m path (0 : Inode) := ⟨[],.root⟩
  have secret : ∃ path, AtPath m path (1 : Inode) :=
    rootedChild domain root rt.boot.key.root_mode (by decide)
      (by change inoId m 1 ≠ 0; rw [rt.boot.key.dir_id]; decide) rt.boot.key.dir_nlink
      (by change (inoParent m 1).toNat = 0; rw [rt.boot.key.dir_parent]; rfl)
  rcases (show u.val = 0 ∨ u.val = 1 ∨ u.val = 2 ∨ u.val = 3 by omega) with h | h | h | h
  · rw [show u = 0 from Fin.ext h]
    exact root
  · rw [show u = 1 from Fin.ext h]
    exact secret
  · rw [show u = 2 from Fin.ext h]
    exact rootedChild domain secret rt.boot.key.dir_mode (by decide)
      (by change inoId m 2 ≠ 0; rw [rt.boot.key.key_id]; decide) rt.boot.key.key_nlink
      (by change (inoParent m 2).toNat = 1; rw [rt.boot.key.key_parent]; rfl)
  rw [show u = 3 from Fin.ext h]
  exact rootedChild domain root rt.boot.key.root_mode (by decide)
    (by change inoId m 3 ≠ 0; rw [rt.dir.id]; decide) rt.dir.nlink
    (by change (inoParent m 3).toNat = 0; rw [rt.dir.parent]; rfl)

theorem detachedCwd [Kernel.Proofs.NetworkConfig] {w e sig b j p n ip}
    (ent : PhysicalEntry LiveQueueVisits w e sig b j p)
    (call : IssuedCall w e sig b j p n ip)
    (old : account (traceWith e sig b j).cpu.external)
    {v : Inode} (cwd : v.val = (SlotModel.ProcessRun.cwd (traceWith e sig b j).cpu.external p).toNat)
    (absent : ¬ ∃ path, AtPath (traceWith e sig b j).cpu.external path v) :
    4 ≤ v.val ∧ inoId (traceWith e sig b j).cpu.external v.val ≠ 0 ∧
      0 < count (traceWith e sig b j).cpu.external v ∧
      0 < (inoRefs (traceWith e sig b j).cpu.external v.val).toNat := by
  let m := (traceWith e sig b j).cpu.external
  have high : 4 ≤ v.val := Nat.le_of_not_gt fun low =>
    absent (bootPath ent.src.resources.tables (domainAtIssued ent call) v low)
  have run : SlotModel.Schedule.stateWord m p = 1 :=
    (ProcessRun.field_load _ p (off := 688) (by decide)).trans
      (congrArg UInt32.toBitVec ent.src.user.runnable)
  have one : dir m v p = 1 := by
    unfold dir
    exact ite_eq_left ⟨.inl run,cwd.symm⟩
  have part := member (dir m v) p 16 p.isLt (Nat.le_refl _)
  rw [one] at part
  have pos : 0 < count m v := Nat.le_trans part (Nat.le_add_left _ _)
  obtain ⟨balance,live⟩ := old.2 v high
  exact ⟨high,live pos,pos,by rw [balance (live pos)]; exact pos⟩

end Kernel.Proofs.Direct.ProcessFiles.Regular.Holders
