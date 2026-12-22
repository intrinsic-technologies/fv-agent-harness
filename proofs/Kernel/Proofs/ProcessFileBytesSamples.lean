import Kernel.Proofs.ProcessFileBytesPool
import Kernel.Proofs.ProcessFilesWriteLeafByte

namespace Kernel.Proofs.Direct.ProcessFileBytes
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Proofs.KernelObjects.Ramfs FsRun SlotModel.RamfsWrite SlotModel.ColdGuardWrite
open ProcessFiles.WriteLeaf
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 700000

variable {w : InitialWorld} {x : View} {m a t r : Ram} {s d : Addr}
    {p q i j u k n b : Nat}

theorem sampleOff (own : Owned m) (fs : RamfsInv poolWords m)
    (hi : i < 256) (hq : q/4096 < 2048) (nz : inoBlk m i (q/4096) ≠ 0)
    (fit : q%4096+n ≤ 4096) (dst : d = address (inoBlk m i (q/4096)) q)
    (fr : Frame (SlotModel.RamfsWrite.Outside d n) a t) (hu : u < 256) (hp : p/4096 < 2048)
    (miss : ¬ (u = i ∧ q ≤ p ∧ p < q+n)) :
    sample m t u p = sample m a u p := by
  simp only [sample]
  split
  · rfl
  rename_i live
  have off : ¬ Window d.toNat n (address (inoBlk m u (p/4096)) p) := by
    intro hit
    rw [dst,Window,addressNat nz,addressNat live] at hit
    have src : (inoBlk m u (p/4096)).toNat ≠ 0 := fun z => live (BitVec.eq_of_toNat_eq z)
    have dest : (inoBlk m i (q/4096)).toNat ≠ 0 := fun z => nz (BitVec.eq_of_toNat_eq z)
    have eq : (inoBlk m u (p/4096)).toNat = (inoBlk m i (q/4096)).toNat := by omega
    obtain ⟨same,index⟩ := own.unique _ _ _ _ hu hp hi hq live (BitVec.eq_of_toNat_eq eq)
    exact miss ⟨same,by omega,by omega⟩
  rw [fr _ (.inr ⟨samplePool fs hu hp live,off⟩)]

theorem sampleFillPrefix (own : Owned m) (fs : RamfsInv poolWords m)
    (wr : Writer x s i) (md : Frame Metadata m x.ram) (gap : NeedsFill x i)
    (fr : Frame (SlotModel.RamfsWrite.Outside (fillPa x i) (fillSize x i)) a t)
    (hu : u < 256) (live : p < (inoSize m u).toNat) :
    sample m t u p = sample m a u p := by
  have idx := gapIndex wr gap.1
  have blk : finalBlock x i = inoBlk m i (fileEnd x i/4096) := modelSlot md wr.hi idx
  have nz : inoBlk m i (fileEnd x i/4096) ≠ 0 := blk ▸ gap.2.2
  have lim := fs.size u hu
  refine sampleOff (q := fileEnd x i) own fs wr.hi idx nz ?_ ?_ fr hu (by omega) ?_
  · unfold fillSize gapEnd edge
    omega
  · rw [fillPa,blk]
    rfl
  rintro ⟨same,lo,_⟩
  subst i
  have size : fileEnd x u = (inoSize m u).toNat := congrArg BitVec.toNat (modelSize md wr.hi)
  omega

theorem sampleCopyPrefix (own : Owned m) (fs : RamfsInv poolWords m)
    (wr : Writer x s i) (more : k < x.regs[1].toNat)
    (md : Frame Metadata m a) (nz : blockWord a i x.regs[6] k ≠ 0)
    (fr : Frame (SlotModel.RamfsWrite.Outside (copyPa a i x.regs[6] k) (part x k)) r t)
    (hu : u < 256) (hp : p/4096 < 2048) (done : k + part x k ≤ j)
    (miss : ¬ (u = i ∧ x.regs[6].toNat ≤ p ∧ p < x.regs[6].toNat+j)) :
    sample m t u p = sample m r u p := by
  have idx := blockBound wr.room more
  have eq : blockWord a i x.regs[6] k = blockWord m i x.regs[6] k :=
    modelSlot md wr.hi idx
  have live : blockWord m i x.regs[6] k ≠ 0 := eq ▸ nz
  refine sampleOff (q := x.regs[6].toNat+k) own fs wr.hi idx live
    (chunkBounds x.regs[6] more).2.1 ?_ fr hu hp ?_
  · rw [copyPa,eq]
    rfl
  rintro ⟨same,lo,hi⟩
  change p < x.regs[6].toNat + k + part x k at hi
  exact miss ⟨same,by omega,by omega⟩

theorem sampleZeroPrefix (own : Owned m) (fs : RamfsInv poolWords m) (f : FreeAt m j b)
    (fr : Frame (SlotModel.RamfsWrite.Outside (page (probeIdx m j) b) 4096) a t)
    (hu : u < 256) (hp : p/4096 < 2048) :
    sample m t u p = sample m a u p := by
  simp only [sample]
  split
  · rfl
  rename_i nz
  have bound : probeIdx m j < poolWords := wordIdx_lt (fs.hint.resolve_right (by decide)) f.wordLt
  have bit := f.bitLt
  have pa : (page (probeIdx m j) b).toNat = 0x100000000 + 4096*(64*probeIdx m j+b) := by
    rw [pool_size.2.1] at bound
    unfold page bump
    rw [BitVec.toNat_add,BitVec.toNat_add,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,
      BitVec.toNat_ofNat,BitVec.toNat_ofNat]
    change (( (probeIdx m j % 2^64 * 2^18 % 2^64 + 0x100000000) % 2^64 +
      4096*b % 2^64) % 2^64) = _
    omega
  have off : ¬ Window (page (probeIdx m j) b).toNat 4096
      (address (inoBlk m u (p/4096)) p) := by
    have unused := own.unclaimed (freeAtUnused f) hu hp
    have pos : (inoBlk m u (p/4096)).toNat ≠ 0 := fun z => nz (BitVec.eq_of_toNat_eq z)
    rw [Window,pa,addressNat nz]
    omega
  rw [fr _ (.inr ⟨samplePool fs hu hp nz,off⟩)]

end Kernel.Proofs.Direct.ProcessFileBytes
