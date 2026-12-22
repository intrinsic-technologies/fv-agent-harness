import Kernel.Proofs.ProcessFileRegularCountForkAt
import Kernel.Proofs.ProcessFilePoolDirectory
import Kernel.Proofs.ProcessFileRegularReadv
import Kernel.Proofs.ProcessFilesListRow
import Kernel.Proofs.ProcessFilesChmodRow

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles.Regular.Holders
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Proofs.KernelObjects.FdPipe (openFile)
open ProcessView.Files (Inode Description)
open Direct.ProcessRun (fieldAddr field_workspace)
open RunGuardCold.Fresh (FreshKeep Replied)
open SlotModel.FsRun.FamilyFiles (chmodUpdate chmodPosition scratchRecords)
open SlotModel.FsRecovery.Close (ObjectArea same_file)
open ProcessFilePool.Accounting (stateLow cwdLow)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000

variable {m r : Ram} {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c : PlatformState} {i : Fin 16} {ip : Addr} {j l num : Nat}

theorem replyDirs (rp : Replied w e sig b j i ip l c) (u : Inode) :
    dir c.cpu.external u = dir (traceWith e sig b j).cpu.external u := by
  obtain ⟨_,_,_,ent,_,_,keep,_⟩ := rp.route
  have fr : Frame (FreshKeep i) (traceWith e sig b j).cpu.external c.cpu.external :=
    (ent.frame.mono fun _ hp => hp.1).trans keep
  have word (v : Fin 16) (off : Nat) (lo : 688 ≤ off) (hi : off + 4 ≤ 776) :
      memLoad c.cpu.external (fieldAddr v off) 32 =
        memLoad (traceWith e sig b j).cpu.external (fieldAddr v off) 32 := by
    have area := field_workspace v (off := off) (n := 4) (by omega)
    apply (FreshKeep.word fr v lo hi).load
    exact ⟨area.1,area.2.1,fun _ a z => ⟨a,z⟩⟩
  refine sameDirs ?_ (fun v => word v 724 (by decide) (by decide)) u
  intro v
  unfold active SlotModel.Schedule.stateWord
  rw [word v 688 (by decide) (by decide)]

omit [Kernel.Proofs.NetworkConfig] in
theorem headerBoth (fr : Frame FsRun.Metadata m r)
    (rows : ∀ k : Description, openFile r k = openFile m k)
    (dirs : ∀ u, dir r u = dir m u) (old : both m) : both r := by
  have eq := MetaAgree.of_agreeOn (FsRun.metadata_agreement fr)
    (by simp [Kernel.Proofs.SymbolRegions.ramfsInvSupport])
  refine ⟨kept old.1 (fun _ hi => (eq.id hi).symm)
    (fun j hj => (eq.ino j hj 32 32 (by decide)).symm) ?_ dirs,throughMeta fr old.2⟩
  refine sameDescriptions ?_
  intro k
  rw [rows k]
  exact ⟨Iff.rfl,rfl,rfl⟩

theorem listBoth : AtResult both ListAt := by
  intro w e sig b j i n ip t c _ _ out old
  have fr := out.2.2.2.1.tables
  exact headerBoth (fr.mono fun _ hp => .inl hp) (FsRun.TableBytes.ofile fr)
    (replyDirs out.1) old

theorem readBothAt : AtResult both ReadAt := by
  intro w e sig b j i n ip t c _ _ out old
  obtain ⟨rp,_,_,_,arr,_,_,_,_,_,_,_,_,post,mt,_⟩ := out
  have motion := ((ReadMotion.ofFrame arr.records).trans
    (readMotion SlotModel.SysRead.fresh_stack post)).trans
      (ReadMotion.ofFrame (mt.direct.mem.mono fun _ hp => SlotModel.SysSeek.ReadByte.input hp))
  exact headerBoth motion.keep motion.headers (replyDirs rp) old

theorem arrivedBoth (arr : Arrived w e sig b j i ip num l c)
    (old : both (traceWith e sig b j).cpu.external) : both c.cpu.external := by
  obtain ⟨_,_,_,src,_,_,_,_,_,_,_,_,fresh,hd,mt⟩ := arr
  have before : Frame (SlotModel.SysSeek.preserved i)
      (traceWith e sig b j).cpu.external c.cpu.external :=
    (src.frame.mono fun _ hp => hp.1).trans (RunGuardCold.Fresh.toEntry fresh hd mt)
  exact replyBoth before old

omit [Kernel.Proofs.NetworkConfig] in
private theorem modeStore {u : Nat} (hu : u < 256) (arg : Addr) (old : both m) :
    both (chmodUpdate m u arg) := by
  have data := ChmodData.update (m := m) (arg := arg) hu
  have fr : Frame (fun p => p.toNat < 0x222ae0) m (chmodUpdate m u arg) := by
    have pos : 0x222ae0 ≤ (inodeAddr u + 16).toNat ∧
        (inodeAddr u + 16).toNat + 4 ≤ 0x4292e0 := chmodPosition hu
    unfold chmodUpdate
    refine Frame.afterWrite _ _ _ (.refl _) (by omega) ?_
    intro p hp lo _
    omega
  have low : Frame (fun p => p.toNat < 0x211d60) m (chmodUpdate m u arg) :=
    fr.mono fun _ hp => by omega
  have files : Frame ObjectArea m (chmodUpdate m u arg) := fr.mono fun _ hp => hp.2
  refine ⟨kept old.1 (fun j hj => (data.id ⟨j,hj⟩).symm)
    (fun j hj => (chmodField m hu arg ⟨j,hj⟩ 32 32 (by decide) (.inr (by decide))).symm)
    ?_ ?_,permissions hu arg old.2⟩
  · refine sameDescriptions ?_
    intro k
    rw [same_file files k]
    exact ⟨Iff.rfl,rfl,rfl⟩
  refine sameDirs ?_ (cwdLow low)
  intro v
  unfold active SlotModel.Schedule.stateWord
  rw [stateLow low v]

theorem chmodBoth : AtResult both ChmodStop := by
  intro w e sig b j i n ip t c _ _ out old
  obtain ⟨_,_,_,_,_,arr,_,y,z,pre,_,result,mt⟩ := out
  have prior := readBoth (scratchRecords pre.frame) (arrivedBoth arr old)
  refine readBoth (m := z.ram) (mt.mem.mono fun _ hp => hp.input) ?_
  rcases result with ⟨_,_,back⟩ | ⟨_,_,_,hi,_,back⟩
  · rw [back.ram]
    exact prior
  rw [back.ram]
  exact modeStore hi _ prior

end Kernel.Proofs.Direct.ProcessFiles.Regular.Holders
