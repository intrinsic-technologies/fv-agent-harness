import Kernel.Proofs.ProcessFileBytesRegion
import Kernel.Proofs.ProcessFileBytesIntervals

namespace Kernel.Proofs.Direct.ProcessFileBytes
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open Kernel.Proofs.KernelObjects.Ramfs ProcessFiles
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {s : TraceStates} {i j k pos : Nat} {u : Files.Inode} {m n : Ram}

theorem Region.header (u : Files.Inode) : Inside (Region u) (inodeAddr u.val) 16 := by
  unfold Inside
  rw [inodeAddr_toNat u.isLt]
  exact ⟨by omega,by omega,fun _ lo hi => .inl ⟨lo,hi⟩⟩

theorem Region.page (u : Files.Inode) (hk : k < 2048) :
    Inside (Region u) (blkAddr u.val k) 4 := by
  unfold Inside
  rw [blkAddr_toNat u.isLt hk]
  exact ⟨by omega,by omega,fun _ lo hi => .inr (.inl ⟨by omega,by omega⟩)⟩

theorem Region.ofFrames (fr : Frame FsRun.Metadata m n)
    (pool : Frame c6iMetalLayout.ramfsPool.contains m n) (u : Files.Inode) :
    Frame (Region u) m n := by
  intro q hq
  rcases hq with id | blk | data
  · unfold Window at id
    exact fr q (.inr ⟨by omega,by omega⟩)
  · unfold Window at blk
    exact fr q (.inr ⟨by omega,by omega⟩)
  exact pool q data

theorem Region.length (fr : Frame (Region u) m n) : Files.size n u = Files.size m u := by
  have eq : inoSize n u.val = inoSize m u.val :=
    fr.load (n := 64) ((header u).sub 8 8 (by decide))
  rw [size_read,size_read,eq]

theorem Region.cell (fr : Frame (Region u) m n) (fs : RamfsInv FsRun.poolWords m)
    (live : pos < Files.size m u) :
    Files.generation n u = Files.generation m u ∧ Files.byte n u pos = Files.byte m u pos := by
  constructor
  · rw [generation_read,generation_read]
    apply fr.load
    obtain ⟨hi,lo,inside⟩ := header u
    exact ⟨by omega,lo,fun p l r => inside p l (by omega)⟩
  rw [size_read] at live
  have limit := fs.size _ u.isLt
  have idx : pos / 4096 < 2048 := by omega
  have eq : inoBlk n u.val (pos/4096) = inoBlk m u.val (pos/4096) :=
    fr.load (n := 32) (page u idx)
  simp only [Files.byte,block_read _ u idx,eq]
  split
  · rfl
  unfold ramReadByte
  exact congrArg (fun v : Option UInt8 => v.getD 0)
    (fr _ (.inr (.inr (poolAddress (pos := pos) (fs.blk _ _ u.isLt idx)))))

theorem Protected.interval (h : Protected s i j) (live : 0 < Files.size (s j).cpu.external u)
    (lo : i ≤ k) (hi : k ≤ j) : Frame (Region u) (s i).cpu.external (s k).cpu.external := by
  induction lo with
  | refl => exact .refl _
  | @step t le ih => exact (ih (by omega)).trans (h u live t le hi)

theorem Protected.backward (h : Protected s i j) (fs : RamfsInv FsRun.poolWords (s i).cpu.external) :
    Backward s i j := by
  intro u pos present l lo hi
  have live := Nat.lt_of_le_of_lt (Nat.zero_le pos) present
  have a := h.interval live lo hi
  have b := h.interval live (Nat.le_trans lo hi) (Nat.le_refl _)
  rw [Region.length b] at present
  obtain ⟨gen,byte⟩ := Region.cell a fs present
  obtain ⟨last,value⟩ := Region.cell b fs present
  exact ⟨gen.trans last.symm,by rw [Region.length a]; exact present,byte.trans value.symm⟩

end Kernel.Proofs.Direct.ProcessFileBytes
