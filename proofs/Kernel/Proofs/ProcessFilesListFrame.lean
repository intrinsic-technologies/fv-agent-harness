import Kernel.Proofs.ProcessFilesListSteps
import Kernel.Proofs.ProcessFilesReadFrame

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles.Listing
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Guarantees Kernel.Spec.Statement Kernel.Spec.Execution
open SlotModel.FsRun.FamilyFiles
open ProcessView.Files (Inode nameAt dirent)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c d : PlatformState} {o : StepObs} {k t : Nat} {m n : Ram}
  {u : Inode} {bytes name : List UInt8}

theorem poolStep (hw : valid w) (hit : DentsVisit w e sig b t c d o) :
    Frame c6iMetalLayout.ramfsPool.contains c.cpu.external d.cpu.external := by
  rcases hit.1 with step | step | ⟨i,cp⟩
  · exact (SlotModel.ClockRow.checkedOutside step.1.1.kernel).mono fun _ hp => poolOutside hw hp
  · exact (SlotModel.ClockRow.checkedOutside step.1.1.kernel).mono fun _ hp => poolOutside hw hp
  have step := cp.1.1.1.1
  have avoid : SlotModel.SysTransition.StoresAvoid c6iMetalLayout.ramfsPool.contains e sig t c := by
    intro p v mem hp
    have outside := poolOutside hw hp
    have slot := (step.trace.journal mem outside.2 outside.1.1).2.1
    have lo := (c6iMetalLayout_slotBounds i).1
    have hi : p.toNat < 47 * 2^30 := hp.2
    omega
  obtain ⟨_,ret,fr⟩ := RunService.cpu_frame step.replays avoid
  exact fr.trans (device_frame_on step.edge ret step.trace.dma
    (SlotModel.SysTransition.trace_bar step.trace) (HighCopy.PoolBacked.off_nic hw))

theorem pool (hw : valid w) (path : Span e sig (DentsVisit w e sig b) k c t d) :
    Frame c6iMetalLayout.ramfsPool.contains c.cpu.external d.cpu.external :=
  path.fold (fun _ y => Frame c6iMetalLayout.ramfsPool.contains c.cpu.external y.cpu.external)
    (.refl _) fun _ _ _ _ prev _ hit => prev.trans (poolStep hw hit)

omit [Kernel.Proofs.NetworkConfig] in
theorem tables (fr : Frame dentsKeep m n) : Frame FsRun.TableBytes m n := by
  apply fr.mono
  intro p hp
  exact DentsProtected.before (.inr hp)

omit [Kernel.Proofs.NetworkConfig] in
theorem stagedInput (i : Nat) (hi : i < 4096) : Inputs (0x629980 + bump i) := by
  apply SlotModel.Workspace.input
  left
  unfold bump
  rw [addr_sum _ _ (by simp only [BitVec.reduceToNat]; omega)]
  simp only [BitVec.reduceToNat]
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem Staged.frame (data : Staged m bytes) (bound : bytes.length ≤ 4096)
    (fr : Frame Inputs m n) : Staged n bytes := by
  intro i hi
  exact (fr _ (stagedInput i (by omega))).trans (data i hi)

omit [Kernel.Proofs.NetworkConfig] in
theorem length_dirent (named : nameAt m u name) : (dirent m u name).length = 72 := by
  have := named.1
  simp only [dirent,Elf.littleEndianBytes,List.length_append, List.length_cons,
    List.length_nil,List.length_replicate,List.toList_toArray,List.length_map,List.length_range]
  omega

end Kernel.Proofs.Direct.ProcessFiles.Listing
