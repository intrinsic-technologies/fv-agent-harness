import Kernel.Proofs.ProcessFilesWriteLeafByte
import Kernel.Proofs.ProcessFilesWriteLeafTransfer

namespace Kernel.Proofs.Direct.ProcessFiles.WriteLeaf
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Proofs.KernelObjects.Ramfs FsRun SlotModel.RamfsWrite SlotModel.ColdGuardWrite
open SlotModel.DwordCompare.Write (kbuf)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

variable {w : InitialWorld} {x : View} {m a r t : Ram} {i p u k j : Nat} {s : Addr}

theorem samplePadding (old : Blocks m) (fs : RamfsInv poolWords m) (wr : Writer x s i)
    (md : Frame Metadata m x.ram) (pad : Padded x i a) (hu : u < 256) (hp : p/4096 < 2048) :
    sample m a u p =
      if u = i ∧ (inoSize m i).toNat ≤ p ∧ p < x.regs[6].toNat then 0
      else sample m x.ram u p := by
  have size : fileEnd x i = (inoSize m i).toNat := congrArg BitVec.toNat (modelSize md wr.hi)
  rw [← size]
  by_cases hole : inoBlk m u (p/4096) = 0
  · simp [sample,hole]
  have must : u = i ∧ fileEnd x i ≤ p ∧ p < x.regs[6].toNat →
      NeedsFill x i ∧ p < gapEnd x i := by
    rintro ⟨same,lo,lt⟩
    subst u
    have live := old.live i (p/4096) wr.hi hp hole
    have eq : fileEnd x i/4096 = p/4096 := by omega
    refine ⟨⟨by omega,by omega,?_⟩,?_⟩
    · rw [finalBlock,eq,modelSlot md wr.hi hp]
      exact hole
    · unfold gapEnd edge
      omega
  unfold Padded at pad
  by_cases fill : NeedsFill x i
  · rw [ite_eq_left fill] at pad
    have idx := gapIndex wr fill.1
    have blk : finalBlock x i = inoBlk m i (fileEnd x i/4096) := modelSlot md wr.hi idx
    have nz : inoBlk m i (fileEnd x i/4096) ≠ 0 := blk ▸ fill.2.2
    have small : fileEnd x i%4096 + fillSize x i ≤ 4096 := by
      unfold fillSize gapEnd edge
      omega
    have dst : fillPa x i = address (inoBlk m i (fileEnd x i/4096)) (fileEnd x i) := by
      rw [fillPa,blk]
      rfl
    rw [samplePut (f := fun _ => 0) old.toOwned fs wr.hi idx nz small dst
      (fun _ lt => clearedRead pad lt) pad.frame hu hp]
    by_cases hit : u = i ∧ fileEnd x i ≤ p ∧ p < x.regs[6].toNat
    · have := (must hit).2
      rw [ite_eq_left hit,ite_eq_left (show u = i ∧ fileEnd x i ≤ p ∧
        p < fileEnd x i + fillSize x i by unfold fillSize; omega)]
    rw [ite_eq_right hit,ite_eq_right (show ¬ (u = i ∧ fileEnd x i ≤ p ∧
      p < fileEnd x i + fillSize x i) by unfold fillSize gapEnd; omega)]
  rw [ite_eq_right fill] at pad
  rw [ite_eq_right (fun hit => fill (must hit).1)]
  exact sampleFrame fs hu hp pad

theorem sampleCopy (wr : Writer x s i) (more : k < x.regs[1].toNat)
    (now : Current w x s i m a) (owner : Owned m) (fs : RamfsInv poolWords m)
    (nz : blockWord a i x.regs[6] k ≠ 0) (copy : SlotModel.ColdGuardWrite.Copied w x s i k a t)
    (hu : u < 256) (hp : p/4096 < 2048) :
    sample m t u p =
      if u = i ∧ x.regs[6].toNat+k ≤ p ∧ p < x.regs[6].toNat+(k+part x k)
      then ramReadByte x.ram (kbuf + bump (p-x.regs[6].toNat)) else sample m a u p := by
  have idx := blockBound wr.room more
  have eq : blockWord a i x.regs[6] k = blockWord m i x.regs[6] k :=
    modelSlot now.model wr.hi idx
  have live : blockWord m i x.regs[6] k ≠ 0 := eq ▸ nz
  have bounds := chunkBounds x.regs[6] more
  have dst : copyPa a i x.regs[6] k = address (blockWord m i x.regs[6] k)
      (x.regs[6].toNat+k) := by
    rw [copyPa,eq]
    rfl
  have put : ∀ j, j < part x k → peek t (copyPa a i x.regs[6] k + bump j) =
      some (ramReadByte x.ram (kbuf + bump (k+j))) := by
    intro j lt
    have tight : k+part x k ≤ x.regs[1].toNat := bounds.2.2
    have limit := wr.limit
    have buf : x.regs[2] = kbuf := wr.buf
    have inside : Window 0x629980 4096 (kbuf + bump (k+j)) := by
      have lo : kbuf.toNat = 0x629980 := rfl
      rw [Window,bump,addr_sum _ _ (by omega)]
      omega
    have sum : kbuf + bump k + bump j = kbuf + bump (k+j) := by
      unfold bump
      rw [BitVec.add_assoc,BitVec.ofNat_add]
    rw [copy.bytes j lt,buf,sum]
    exact congrArg (fun v : Option UInt8 => some (v.getD 0))
      (now.changed.source wr.stack wr.hi _ inside)
  have frame : Frame (fun p => c6iMetalLayout.ramfsPool.contains p ∧
      ¬ Window (copyPa a i x.regs[6] k).toNat (part x k) p) a t := by
    refine copy.frame.mono fun q h => ?_
    have := wr.stack.hi
    have lo : 0x100000000 ≤ q.toNat := h.1.1
    exact ⟨h.2,by unfold Window; omega⟩
  rw [samplePut (q := x.regs[6].toNat+k) (n := part x k)
    (f := fun j => ramReadByte x.ram (kbuf + bump (k+j))) owner fs wr.hi idx live
    bounds.2.1 dst put frame hu hp,Nat.add_assoc x.regs[6].toNat k (part x k)]
  split
  · rename_i hit
    rw [show k + (p-(x.regs[6].toNat+k)) = p-x.regs[6].toNat by omega]
  · rfl

theorem sampleSequence (wr : Writer x s i) (hu : u < 256) (hp : p/4096 < 2048)
    (seq : Sequence w x s i m k a r j t) (fs : RamfsInv poolWords m) (owner : Owned m) :
    k ≤ j ∧ inoSize r u = inoSize m u ∧ RamfsInv poolWords r ∧
      sample r t u p =
        if u = i ∧ x.regs[6].toNat+k ≤ p ∧ p < x.regs[6].toNat+j
        then ramReadByte x.ram (kbuf + bump (p-x.regs[6].toNat)) else sample m a u p := by
  induction seq with
  | done fr =>
    refine ⟨Nat.le_refl _,rfl,fs,?_⟩
    split
    · omega
    exact sampleFrame fs hu hp fr
  | step more pick now nz copy rest ih =>
    obtain ⟨_,get⟩ := pick.pick
    have idx := blockBound wr.room more
    have next := fsGetBlock fs wr.hi idx get
    have owns := owner.getBlock fs wr.hi idx get
    obtain ⟨le,size,finalFs,read⟩ := ih next owns
    refine ⟨by omega,size.trans (getBlockSize fs wr.hi idx get hu),finalFs,?_⟩
    rw [read,sampleCopy wr more now owns next nz copy hu hp,
      samplePick owner fs wr.hi idx pick hu hp]
    repeat' first | rfl | omega | split

end Kernel.Proofs.Direct.ProcessFiles.WriteLeaf
