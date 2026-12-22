import Kernel.Proofs.ProcessFilesRemovePaths
import Kernel.Proofs.ProcessFilesRemovePlan
import Kernel.Proofs.ProcessFilesMkdirDelta
import Kernel.Proofs.ProcessFilesChmodSource

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.KernelObjects.Ramfs
open ProcessView.Files
open SlotModel.FsRun
open SlotModel.FsRun.Paths (pathScratch callerUid)
open SlotModel.FsRun.Paths.Remove (Kind inoWord Permitted Resolved)
open ProcessRun (fieldAddr field_nat)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a h : PlatformState} {i : Fin 16} {j l : Nat} {ip : Addr} {x z : View}

omit [Kernel.Proofs.NetworkConfig] in
theorem removeScratch (c : Paths.Remove.Call .unlink i (view h).regs (view h).ram x)
    (mt : Matches x (view a)) :
    Frame (fun p => Inputs p ∧ ¬ pathScratch p) h.cpu.external a.cpu.external := by
  refine (c.scratch mt).mono ?_
  intro p hp
  refine ⟨hp.1,?_⟩
  have out := hp.2
  unfold pathScratch Window at out
  unfold FamilyFiles.Scratch Window
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem removeResolvedFrame (c : Paths.Remove.Call .unlink i (view h).regs (view h).ram x)
    (mt : Matches x (view a)) (post : ProcessPath.Post a i 0x123fe40 (Kind.unlink.pc 42) z) :
    Frame (fun p => Inputs p ∧ ¬ pathScratch p) h.cpu.external z.ram := by
  refine (removeScratch (h := h) c mt).trans (post.linked.frame.mono ?_)
  intro p hp
  have outside := hp.2
  unfold pathScratch Window at outside
  unfold Resolve.outside Resolve.scratchSafe Resolve.OutsideCopy
  rw [mt.regs,c.path,c.name,c.dir,c.ino]
  unfold Window
  simp only [BitVec.reduceToNat]
  omega

theorem removeTable (arr : Arrived w e sig b j i ip 14 l h)
    (c : Paths.Remove.Call .unlink i (view h).regs (view h).ram x)
    (mt : Matches x (view a)) (post : ProcessPath.Post a i 0x123fe40 (Kind.unlink.pc 42) z) :
    Frame (Window 0x222ae0 0x206800) (traceWith e sig b j).cpu.external z.ram := by
  refine (arr.scalar.tables.mono ?_).trans (scratchTable (removeResolvedFrame (h := h) c mt post))
  intro p hp
  exact .inl (.inr ⟨hp.1,by unfold Window at hp; omega⟩)

theorem removeUid (arr : Arrived w e sig b j i ip 14 l h)
    (resolved : Resolved .unlink i (view h).regs (view h).ram z) :
    (callerUid i z.ram).toNat =
      (Transport.procField ProcessView.link (traceWith e sig b j) i ProcessView.link.procUidOff).toNat := by
  have role : Inside (fun p => Inputs p ∧ RunGuardCold.Fresh.BodyKeep p) (fieldAddr i 700) 4 := by
    unfold Inside
    rw [field_nat i (by decide)]
    refine ⟨by omega,by omega,?_⟩
    intro p lo hi
    exact ⟨SlotModel.Workspace.input (.inl ⟨by omega,by omega⟩),.inl (by omega)⟩
  exact congrArg BitVec.toNat ((resolved.effect.keep.load (n := 32) role).trans
    ((arr.pathField (off := 700) (by decide) (by decide)).trans
      (ProcessRun.field_load _ i (off := 700) (by decide))))

omit [Kernel.Proofs.NetworkConfig] in
theorem removeAccess {m r : Ram} {u : Inode} {rs : ProcessRun.Regs} {path : Path}
    (fr : Frame (Window 0x222ae0 0x206800) m z.ram)
    (resolved : Resolved .unlink i rs r z) (ok : Permitted i z)
    (index : u.val = (inoWord z.ram).toNat)
    (uniq : ProcessPath.Unique) (siblings : ProcessPath.Siblings m)
    (old : AtPath m path u) : CanMove m (callerUid i z.ram).toNat path := by
  intro v p look up
  have eq : v = u := uniq siblings look old
  subst v
  have par : inoParent m u.val = inoParent z.ram u.val := Fields.table fr u.isLt 24 32 (by decide)
  rw [parent_read,par,index,(resolved.success ok.success).parent ok.found] at up
  have pass := ok.pass
  rw [up] at pass
  have can := (canMoveParent i z.ram p).mp pass
  have md : inoMode m p.val = inoMode z.ram p.val := Fields.table fr p.isLt 16 32 (by decide)
  have own : inoUid m p.val = inoUid z.ram p.val := Fields.table fr p.isLt 20 32 (by decide)
  unfold Can at can ⊢
  rw [mode_read,owner_read,md,own]
  rw [mode_read,owner_read] at can
  exact can

end Kernel.Proofs.Direct.ProcessFiles
