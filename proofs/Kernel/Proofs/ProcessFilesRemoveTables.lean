import Kernel.Proofs.ProcessFilesRemoveTransition
import Kernel.Proofs.ProcessFilesRemoveRow
import Kernel.Proofs.ProcessFileRegularLive
import Kernel.Proofs.ProcessFilesSeekPhysical

namespace Kernel.Proofs.Direct.ProcessFiles.Regular
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Proofs.KernelObjects.FdPipe (openFile)
open SlotModel.FsRun.Paths.Remove (Edited Untouched)
open SlotModel.FsRun.Open.Rollback (unlinked links)
open SlotModel.DwordCompare.Write (position)
open SlotModel.SysSeek (ReadByte rowRead)
open ProcessView.Files (Inode Description)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {m n : Ram} {k : Nat} {rs : ProcessRun.Regs} {x : View}

private theorem removeNode (lo : 4 ≤ k) (hi : k < 256)
    (edit : Edited rs m k x) (last : Frame ReadByte x.ram n)
    (u : Inode) (live : inoId n u.val ≠ 0) :
    inoId m u.val = inoId n u.val ∧ inoMode m u.val = inoMode n u.val ∧
      inoSize m u.val = inoSize n u.val := by
  have rm := Removed.ofEdit edit lo hi
  have eq := metaTable (last.mono fun _ hp => .inl hp)
  rw [← eq.id u.isLt] at live ⊢
  rw [← eq.mode u.isLt,← eq.size u.isLt]
  by_cases same : k = u.val
  · subst k
    obtain ⟨gen,size,_⟩ := rm.live live
    refine ⟨gen,?_,size⟩
    rcases edit.2.2 with h | ⟨z,_,_,_,h⟩
    · rw [h]
      have := inodeAddr_bounds hi
      have atLink := links hi
      have atMode : (inodeAddr u.val + 16).toNat = (inodeAddr u.val).toNat + 16 :=
        fieldAddr_toNat hi (c := 16) (by decide)
      unfold inoMode unlinked
      exact (read_past m (inodeAddr u.val + 28) (0#32) (inodeAddr u.val + 16) 32
        (by unfold Separate; omega)).symm
    rw [h] at live
    exact (live (clearGeneration hi z)).elim
  have f := rm.other u.val u.isLt same
  exact ⟨f.id,f 16 32 (by decide),f 8 64 (by decide)⟩

theorem removeDescription (lo : 4 ≤ k) (hi : k < 256)
    (edit : Edited rs m k x) (last : Frame ReadByte x.ram n) (o : Description) :
    (openFile n o).refs = (openFile m o).refs ∧ ofKind n o.val = ofKind m o.val ∧
      ofObj n o.val = ofObj m o.val ∧ position n o = position m o := by
  have fr : Frame (Window 0x211d60 0xc00) m n := by
    refine ((removeChange edit lo hi).frame.mono ?_).trans (last.mono fun _ hp => .inr hp)
    intro p hp
    have := inodeAddr_bounds hi
    unfold Untouched Window
    unfold Window at hp
    simp only [BitVec.reduceToNat]
    omega
  have area : Inside (Window 0x211d60 0xc00) (ofileAddr o.val) 24 := by
    have := ofileAddr_bounds o.isLt
    exact ⟨by omega,by omega,fun _ _ _ => ⟨by omega,by omega⟩⟩
  refine ⟨?_,fr.load (n := 32) (area.sub 4 4 (by decide)),
    fr.load (n := 32) (area.sub 8 4 (by decide)),fr.load (n := 64) (area.sub 16 8 (by decide))⟩
  have first := area.sub 0 4 (by decide)
  rw [show ofileAddr o.val + BitVec.ofNat 64 0 = ofileAddr o.val from BitVec.add_zero _] at first
  rw [FsRun.file_read,FsRun.file_read]
  exact congrArg BitVec.toNat (fr.load (n := 32) first)

private theorem keepLive (old : LiveTables m)
    (node : ∀ u : Inode, inoId n u.val ≠ 0 →
      inoId m u.val = inoId n u.val ∧ inoMode m u.val = inoMode n u.val ∧
      inoSize m u.val = inoSize n u.val)
    (row : ∀ o : Description, (openFile n o).refs = (openFile m o).refs ∧
      ofKind n o.val = ofKind m o.val ∧ ofObj n o.val = ofObj m o.val ∧
      position n o = position m o) :
    LiveTables n := by
  constructor
  · intro u active
    obtain ⟨gen,mode,size⟩ := node u active
    unfold Node
    rw [← mode,← size]
    exact old.nodes u (fun zero => active (gen.symm.trans zero))
  intro o busy u obj active
  obtain ⟨refs,tag,key,pos⟩ := row o
  obtain ⟨gen,mode,_⟩ := node u active
  rw [refs] at busy
  rw [key] at obj
  unfold Row
  rw [tag,← mode,pos]
  exact old.rows o busy u obj (fun zero => active (gen.symm.trans zero))

private theorem liveOnReads (old : LiveTables m) (fr : Frame ReadByte m n) : LiveTables n := by
  have low : Frame FsRun.TableBytes m n := fr.mono fun _ hp => .inl hp
  have eq := metaTable low
  refine keepLive old (fun u _ => ⟨eq.id u.isLt,eq.mode u.isLt,eq.size u.isLt⟩) ?_
  intro o
  rw [FsRun.TableBytes.ofile low]
  exact ⟨rfl,rowRead fr o 4 32 (by decide),rowRead fr o 8 32 (by decide),
    rowRead fr o 16 64 (by decide)⟩

theorem LiveTables.remove (old : LiveTables m)
    (lo : 4 ≤ k) (hi : k < 256) (edit : Edited rs m k x) (last : Frame ReadByte x.ram n) :
    LiveTables n :=
  keepLive old (removeNode lo hi edit last) (removeDescription lo hi edit last)

variable [Kernel.Proofs.NetworkConfig]

theorem removeLive : AtResult LiveTables RemoveAt := by
  intro w e sig b j i n ip t c _ _ stop old
  rcases stop.transition with fr | ⟨_,_,_,_,before,lo,hi,edit,last⟩
  · exact liveOnReads old fr
  exact (liveOnReads old before).remove lo hi edit last

theorem removeLiveRow (plan : ProcessPath.Plan)
    (denied : DenialRow LiveTables) (scalar : ScalarRow LiveTables) :
    CallRow LiveTables (fun nr => nr = 14) :=
  removeRow plan denied scalar removeLive

end Kernel.Proofs.Direct.ProcessFiles.Regular
