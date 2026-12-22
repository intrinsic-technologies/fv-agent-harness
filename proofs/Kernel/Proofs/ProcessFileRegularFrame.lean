import Kernel.Proofs.ProcessFileRegularState
import Kernel.Proofs.FsRecoveryForkTables
import Kernel.Proofs.ProcessFilesPermissions
import Kernel.Proofs.ProcessFilesSeekPhysical

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles.Regular
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World Kernel.Spec.Statement
open Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Proofs.KernelObjects.FdPipe (openFile)
open SlotModel.DwordCompare.Write (position)
open SlotModel.SysSeek (ReadByte rowRead)
open ProcessView.Files (File Description Inode mode size offset generation)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {m n : Ram} {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x : PlatformState} {j fd : Nat} {i : Fin 16} {k : Description} {u : Inode}

omit [Kernel.Proofs.NetworkConfig] in
theorem Tables.frame (t : Tables m) (fr : Frame ReadByte m n) : Tables n := by
  have low : Frame FsRun.TableBytes m n := fr.mono fun _ hp => .inl hp
  have eq := metaTable low
  constructor
  · intro v live
    rw [← eq.id v.isLt] at live
    unfold Node
    rw [← eq.mode v.isLt,← eq.size v.isLt]
    exact t.nodes v live
  · intro o busy v obj
    have key : ofObj n o.val = ofObj m o.val := rowRead fr o 8 32 (by decide)
    have kind : ofKind n o.val = ofKind m o.val := rowRead fr o 4 32 (by decide)
    have pos : position n o = position m o := rowRead fr o 16 64 (by decide)
    rw [FsRun.TableBytes.ofile low] at busy
    rw [key] at obj
    unfold Row
    rw [kind,← eq.mode v.isLt,pos]
    exact t.rows o busy v obj

omit [Kernel.Proofs.NetworkConfig] in
theorem Tables.framed : Framed Tables := by
  intro m n fr h
  apply h.frame
  apply fr.mono
  rintro p (hp | hp)
  · exact hp.records
  exact ⟨by omega,by omega⟩

theorem UserTables.physical (t : UserTables) (hb : Booted pin w e b)
    (cov : CoveredPrefix e sig b j) (user : (traceWith e sig b j).cpu.CPL = 3) :
    Tables (traceWith e sig b j).cpu.external := by
  have sim : Refinement.Match e sig b := ProcessBoundary.replay hb
  rw [sim.state cov] at user ⊢
  exact t hb (sim.covered.mp cov) user

omit [Kernel.Proofs.NetworkConfig] in
theorem Tables.file (t : Tables x.cpu.external) (held : File x i fd k u) :
    Row x.cpu.external k u := by
  refine t.rows k ?_ u (object_at held)
  obtain ⟨⟨_,_,_,busy⟩,_⟩ := held
  rw [FsRecovery.file_refs]
  exact fun zero => busy (UInt32.toNat_inj.mp zero)

theorem UserTables.files (t : UserTables) : FileAtCall w e sig b := by
  intro i j k u hb cov call held
  have row := (t.physical hb (cov.mono (Nat.le_succ _)) call.1).file held
  constructor
  · intro file
    obtain ⟨md,pos⟩ := row.1 file
    rw [mode_read,← position_at]
    exact ⟨by simpa only [BitVec.toNat_and,BitVec.reduceToNat] using
      congrArg BitVec.toNat md,pos⟩
  · intro dir
    rw [mode_read]
    simpa only [BitVec.toNat_and,BitVec.reduceToNat] using congrArg BitVec.toNat (row.2 dir)

theorem UserTables.directories (t : UserTables) : DirectorySizeAtCall w e sig b := by
  intro i j hb cov call
  dsimp only
  intro u live dir
  rw [generation_read] at live
  rw [mode_read] at dir
  have node := (t.physical hb (cov.mono (Nat.le_succ _)) call.1).nodes u live
  rcases node with reg | ⟨_,empty⟩
  · have wrong := congrArg BitVec.toNat reg
    simp only [BitVec.toNat_and,BitVec.reduceToNat] at wrong
    exact absurd (wrong.symm.trans dir) (by decide)
  rw [size_read,empty] <;> rfl

end Kernel.Proofs.Direct.ProcessFiles.Regular
