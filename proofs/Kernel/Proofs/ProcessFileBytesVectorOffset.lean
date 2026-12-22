import Kernel.Proofs.ProcessFileBytesExtent
import Kernel.Proofs.ProcessFilesWriteLeafValue
import Kernel.Proofs.ProcessFileBlocksFrame
import Kernel.Proofs.ProcessFileSparseBlocks
import Kernel.Proofs.ProcessPipeVectorFileLog

namespace Kernel.Proofs.Direct.ProcessFileBytes.Vector
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World Kernel.Spec.Guarantees
open Kernel.Proofs.KernelObjects.Ramfs
open ProcessView.Files (File Description Inode size)
open SlotModel.SysSeek (ReadByte rowRead)
open SlotModel.DwordCompare.Write (Source fileIndex filePos appendFlag position outsideOffset)
open ProcessFiles (file_frame object_at size_at size_read)
open ProcessFiles.WriteLeaf (CheckedBlocks Result Splice baseAt positionSum fileChannels)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 950000

variable {w : InitialWorld} {s ret v : Addr} {d c : PlatformState} {f : View}
    {p : Fin 16} {fd : Nat} {u : Inode} {o : Description}

theorem stackOffset (hw : valid w) (file : File d p fd o u)
    (blocks : CheckedBlocks d.cpu.external)
    (fr : Frame (ProcessPipeVector.Outside w) d.cpu.external c.cpu.external) :
    File c p fd o u ∧ CheckedBlocks c.cpu.external ∧
      (filePos c.cpu.external o).toNat = (filePos d.cpu.external o).toNat := by
  have rows : Frame ReadByte d.cpu.external c.cpu.external := by
    refine fr.mono ?_
    intro q h
    refine ⟨Inputs.stable hw (ReadByte.input h),fun bad => ?_⟩
    have low := bad.1
    rcases h with table | row
    · have := (FsRun.TableBytes.records table).2
      omega
    have := row.2
    omega
  exact ⟨file_frame (rows.mono fun _ hp => .inl hp) file,
    blocks.frame (rows.mono fun _ hp => .inl (.inl hp)),
    (baseAt rows file).trans (baseAt (.refl _) file).symm⟩

private theorem keepAppend (src : Source w p s ret (view d))
    (wr : SlotModel.DwordCompare.Write.Written w (view d) p s ret o v f)
    {m : Ram} (kept : Frame ReadByte f.ram m) :
    appendFlag m o = appendFlag d.cpu.external o := by
  have bounds := ofileAddr_bounds o.isLt
  have field : memLoad f.ram (ofileAddr o.val + 13) 8 =
      memLoad d.cpu.external (ofileAddr o.val + 13) 8 := by
    apply wr.frame.load
    refine Inside.plus (k := 13) (by omega) (by omega) ?_
    intro a lo hi
    refine ⟨⟨src.area.meta (view d) (by
      unfold SlotModel.DwordCompare.Write.belowBuffer
      omega),?_⟩,?_⟩
    · unfold outsideOffset Window
      omega
    exact SlotModel.ColdGuardWrite.outside.ofile (src.area.deep src.deep)
      wr.reg.bound o (by unfold Window; omega)
  have after : memLoad m (ofileAddr o.val + 13) 8 = memLoad f.ram (ofileAddr o.val + 13) 8 :=
    rowRead kept o 13 8 (by decide)
  rw [appendFlag,appendFlag,after,field]

theorem nextOffset (src : Source w p s ret (view d))
    (file : File d p fd o u) (blocks : CheckedBlocks d.cpu.external)
    (result : Result w (view d) p s ret o Splice f)
    (reg : f.regs[0] = v)
    (mt : Direct.HighCert.Matches (fun _ => False) f (view c))
    (ok : 0 ≤ v.toInt) :
    File c p fd o u ∧ CheckedBlocks c.cpu.external ∧
      (filePos c.cpu.external o).toNat = (filePos d.cpu.external o).toNat + v.toNat := by
  have rows : Frame ReadByte f.ram c.cpu.external :=
    mt.direct.mem.mono fun _ hp => ReadByte.input hp
  have fields : Frame FsRun.Metadata f.ram c.cpu.external :=
    rows.mono fun _ hp => .inl (.inl hp)
  have len := (scalarExtent src blocks.toBlocks result reg mt u).2
  rw [← reg] at ok len ⊢
  cases result with
  | denied q =>
    rw [q.ax] at ok
    exact absurd ok (by decide)
  | fault _ q =>
    rw [q.out.ax] at ok
    exact absurd ok (by decide)
  | @file val a b wr _ entry exit report done =>
    rw [wr.out.ax] at ok len ⊢
    have kept : Frame FsRun.Metadata b.ram c.cpu.external :=
      (done.frame.mono fun _ hp => outsideOffset.tables o (.inl hp)).trans fields
    have after : File c p fd o u := fileChannels
      (wr.channels.trans (FsRun.TableBytes.channels (rows.mono fun _ hp => .inl hp))) file
    refine ⟨after,blocks.moved src.tables.boot.fs ⟨_,.refl _,report.1.after kept⟩,?_⟩
    have idx : fileIndex (view d) o = u.val := object_at file
    have mode := keepAppend src wr rows
    have final : size c.cpu.external u = if 0 < val.toNat then
        max (size d.cpu.external u) ((filePos d.cpu.external o).toNat + val.toNat)
        else size d.cpu.external u := by
      change size c.cpu.external u = (if u.val = fileIndex (view d) o ∧ 0 < val.toInt then
        max (size d.cpu.external u) ((filePos d.cpu.external o).toNat + val.toNat)
        else size d.cpu.external u) at len
      rw [len,idx]
      have := val.isLt
      rw [BitVec.toInt_eq_toNat_cond] at ok ⊢
      repeat' split
      all_goals omega
    have fit : (filePos (view d).ram o).toNat + val.toNat < 2^64 := by
      change (filePos d.cpu.external o).toNat + val.toNat < 2^64
      have pos := (filePos d.cpu.external o).isLt
      split at final
      · rw [size_read] at final
        have := (inoSize c.cpu.external u.val).isLt
        omega
      omega
    have update : position c.cpu.external o = position f.ram o :=
      rowRead rows o 16 64 (by decide)
    by_cases flag : appendFlag d.cpu.external o = 0
    · rw [filePos,mode,ite_eq_left flag,update,wr.pos]
      exact positionSum _ _ _ ok fit
    have app : (filePos d.cpu.external o).toNat = size d.cpu.external u := by
      rw [filePos,ite_eq_right flag,size_at file]
    rw [filePos,mode,ite_eq_right flag,size_at after,app]
    rw [app] at final
    split at final <;> omega

end Kernel.Proofs.Direct.ProcessFileBytes.Vector
