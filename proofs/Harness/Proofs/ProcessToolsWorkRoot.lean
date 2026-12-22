import Harness.Proofs.ProcessToolsWorkPath
import Kernel.Proofs.ProcessFilesInitial
import Kernel.Proofs.ProcessFilesUser
import Harness.Proofs.ProcessPinned

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16384

namespace JobChannel.HTTPS.Agent.ProcessTools
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Execution Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.ProcessView Kernel.Spec.Guarantees.ProcessView.Files
open Kernel.Proofs.Direct Kernel.Proofs.Direct.ProcessFiles
open Kernel.Proofs.KernelObjects.Ramfs
open _root_.JobChannel.Harness (literal)

variable {m : Ram} {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {j : Nat} {r : KernelRun} {p : Fin 16}

private theorem work_link (key : FsRun.Protected w m) (dir : FsRun.WorkDir m)
    (names : ProcessFiles.Namespace m) : AtPath m [literal "work"] KernelRamfs.INO_WORK := by
  refine .child (path := []) (name := [119,111,114,107]) .root ?_ (by decide) ?_ ?_ ?_ ?_
  · have perm : ramReadU32 m (inode 0 + 16) = 0x41ed :=
      UInt32.toBitVec_inj.mp ((PrepMap.load32 m (by decide)).symm.trans key.root_mode)
    rw [mode,perm]
    decide
  · have gen : generation m 3 = 4 := (PrepMap.load64 m (by decide)).symm.trans dir.id
    change generation m 3 ≠ 0
    rw [gen]
    decide
  · exact UInt32.toBitVec_inj.mp ((PrepMap.load32 m (by decide)).symm.trans dir.nlink)
  · have up : ramReadU32 m (inode 3 + 24) = 0 :=
      UInt32.toBitVec_inj.mp ((PrepMap.load32 m (by decide)).symm.trans dir.parent)
    change parent m 3 = _
    rw [parent,up]
    rfl
  · exact packedName [119,111,114,107] (by decide) (by decide) 0x006b726f77
      (by decide) names.workName

private theorem work_tables (hb : Booted pin w e b) (cov : CoveredPrefix e sig b j)
    (user : (traceWith e sig b j).cpu.CPL = 3) :
    FsRun.WorkDir (traceWith e sig b j).cpu.external := by
  have replay : Kernel.Proofs.Refinement.Match e sig b := ProcessBoundary.replay hb
  rw [replay.state cov] at user ⊢
  rcases (ProcessBoundary.family.work.physical.user hb (replay.covered.mp cov) user).hit with
    ⟨_,_,src⟩ | ⟨priv,_,_⟩
  · exact src.resources.tables.dir
  · have bad := priv.symm.trans user
    contradiction

theorem work_root (cov : r.Covered j) (user : User r.state j p)
    (names : ProcessFiles.Namespace (r.state j).cpu.external) :
    AtPath (r.state j).cpu.external [literal "work"] KernelRamfs.INO_WORK := by
  have boot : Booted pin r.world r.env r.initial := by rw [pin_eq_pinned]; exact r.boot
  have key := (ProcessFiles.userStep boot cov user.1).1
  exact work_link key (work_tables boot cov user.1) names

theorem initial_work_root (cov : r.Covered j) (user : User r.state j p)
    (installed : ProcessFiles.Initial (r.state j).cpu.external) :
    AtPath (r.state j).cpu.external [literal "work"] KernelRamfs.INO_WORK :=
  work_root cov user installed.names

end JobChannel.HTTPS.Agent.ProcessTools
