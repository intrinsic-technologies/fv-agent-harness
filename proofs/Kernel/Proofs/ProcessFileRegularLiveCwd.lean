import Kernel.Proofs.ProcessFileRegularParentSpec
import Kernel.Proofs.ProcessFileRegularCountMode
import Kernel.Proofs.FamilyPathsResolveSearch

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles.Regular.Holders
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.KernelObjects.Ramfs
open ProcessView.Files (Inode)
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open SlotModel.SysTransition (IssuedCall)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 750000

theorem cwdLive {w e sig b j p n ip}
    (ent : PhysicalEntry LiveQueueVisits w e sig b j p)
    (_call : IssuedCall w e sig b j p n ip)
    (old : both (traceWith e sig b j).cpu.external)
    (d : Inode) (cwd : d.val = (SlotModel.ProcessRun.cwd (traceWith e sig b j).cpu.external p).toNat) :
    inoId (traceWith e sig b j).cpu.external d.val ≠ 0 := by
  by_cases high : 4 ≤ d.val
  · let m := (traceWith e sig b j).cpu.external
    have run : SlotModel.Schedule.stateWord m p = 1 :=
      (ProcessRun.field_load _ p (off := 688) (by decide)).trans
        (congrArg UInt32.toBitVec ent.src.user.runnable)
    have one : dir m d p = 1 := by
      unfold dir
      exact ite_eq_left ⟨.inl run,cwd.symm⟩
    have part := member (dir m d) p 16 p.isLt (Nat.le_refl _)
    rw [one] at part
    exact (old.1.2 d high).2 (Nat.le_trans part (Nat.le_add_left _ _))
  have rt := ent.src.resources.tables
  rcases (show d.val = 0 ∨ d.val = 1 ∨ d.val = 2 ∨ d.val = 3 by omega) with
    eq | eq | eq | eq
  · rw [eq]; exact old.1.1
  · rw [eq,rt.boot.key.dir_id]; decide
  · rw [eq,rt.boot.key.key_id]; decide
  · rw [eq,rt.dir.id]; decide

end Kernel.Proofs.Direct.ProcessFiles.Regular.Holders
