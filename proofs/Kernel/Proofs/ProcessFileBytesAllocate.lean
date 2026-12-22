import Kernel.Proofs.ProcessFileBytesPublish

namespace Kernel.Proofs.Direct.SlotModel.RamfsWrite
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Guarantees
open _root_.Kernel.Proofs.Direct.FsRun _root_.Kernel.Proofs.KernelObjects.Ramfs
open _root_.Kernel.Proofs.Direct.SlotModel.ColdGuardWrite
open _root_.Kernel.Proofs.Direct.ProcessFileBytes (Point FileData Inodes)
open _root_.Kernel.Proofs.Direct.ProcessFiles.WriteLeaf (Owned sample sampleFrame)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1100000

variable {w : InitialWorld} {C : Prop} {K : Addr → Prop} {m r a t : Ram}
    {s : Addr} {u : ProcessView.Files.Inode} {p i j k n b : Nat} {x y : View}

private theorem clearing (own : Owned m) (fs : RamfsInv poolWords m) (f : FreeAt m j b)
    (md : Frame Metadata m a) (pre : Frame FileData a t)
    (live : p < (inoSize m u.val).toNat)
    (fr : Frame (Outside (page (probeIdx m j) b) 4096) t r) :
    Point u p (inoId m u.val) (sample m a u.val p) r := by
  have lim := fs.size u.val u.isLt
  have pool : PoolFrame a t := pre.mono fun _ h => .inr h
  rw [← sampleFrame fs u.isLt (show p/4096 < 2048 by omega) pool]
  exact Point.zero own fs f
    ((md.mono Inodes.metadata).trans (pre.mono fun _ h => .inl h)) live fr

private theorem clearedOutside {dst d : Addr} (st : Stack s) (span : PoolSpan w dst d 4096)
    (fr : Frame (Direct.HighCopy.offCall s d 4096) t r) :
    Frame (Outside d 4096) t r := by
  intro q h
  rcases h with md | ⟨pool,miss⟩
  · exact offPool.records st (pool_frame span fr) q (TableBytes.records (.inl md))
  have := st.hi
  have lo : 0x100000000 ≤ q.toNat := pool.1
  exact fr q ⟨miss,by unfold Window; omega⟩

theorem ByteTrack.allocate (hw : valid w) (safe : Away w K) (cur : Current w x s i m y.ram)
    (h : ColdGuardWrite.Checked x s i k y.ram y) (st : Stack s)
    (hi : i < 256) (ordinary : i ≠ 2) (idx : blockIndex x.regs[6] k < 2048)
    (hole : blockWord m i x.regs[6] k = 0) (f : FreeAt m j b)
    (own : Owned m) (fs : RamfsInv poolWords m) (live : p < (inoSize m u.val).toNat) :
    ByteTrack w C K (Point u p (inoId m u.val) (sample m y.ram u.val p))
      (allocationCost j b) y (fun z =>
        AtCopy w x s i k (allocation m i (blockIndex x.regs[6] k) j b) z ∧
        Picked i x.regs[6] k m y.ram (allocation m i (blockIndex x.regs[6] k) j b) z.ram) := by
  have src := Point.ofSample (u := u) fs (cur.model.mono Inodes.metadata) live
  have old := scratch_state st cur.state
  have hint := old.boot.fs.hint.resolve_right (by decide)
  have next := f.frame (scratch_meta st cur.model) hint
  have hj : scanIdx y s j < poolWords := wordIdx_lt hint f.wordLt
  have eq : scanIdx y s j = probeIdx m j := probeFrame (scratch_meta st cur.model)
  have hd : 64*scanIdx y s j + b < 64*poolWords := by have := f.bitLt; omega
  obtain ⟨low,span⟩ := freePage old f.wordLt f.bitLt next.clear
  have empty : blockWord y.ram i x.regs[6] k = 0 := (modelSlot cur.model hi idx).trans hole
  unfold allocationCost
  refine (ByteTrack.fromPoint safe src (found h st cur.state empty cur.model f)).bind ?_
  rintro z ⟨c,mask⟩
  refine (ByteTrack.prepareZero safe c mask hj (src.frame (scratchData y st))).bind fun t args => ?_
  have pool : Direct.HighCopy.PoolBacked t.ram := by
    rw [args.ram]
    exact (markState old hj).pool
  have pre : Frame FileData y.ram t.ram := by
    rw [args.ram]
    exact (scratchData y st).trans (markData hj)
  have during : ∀ r, Frame (Outside (page (scanIdx y s j) b) 4096) t.ram r →
      Point u p (inoId m u.val) (sample m y.ram u.val p) r := by
    rw [eq]
    exact fun _ fr => clearing own fs f cur.model pre live fr
  refine (ByteTrack.pool (Retain.zero hw safe args.ip args.sp st args.di span pool)
    during).bind fun v zero => ?_
  have clear := Cleared.ofCall st (pre.mono fun _ hp => .inr hp) span zero.cleared zero.frame
  have before := during v.ram (clearedOutside st span zero.frame)
  obtain ⟨now,saved⟩ := cur.zeroReturn h.toPiece st hj args span zero
  refine (ByteTrack.fromPoint safe before (restoreBlock args h.toPiece zero saved st)).bind ?_
  rintro q ⟨ready,ram⟩
  rw [← ram] at saved now before
  let published := publish q.ram i (blockIndex x.regs[6] k) (64*scanIdx y s j+b)
  have pick : Picked i x.regs[6] k m y.ram (allocation m i (blockIndex x.regs[6] k) j b)
      published := by
    refine .fresh hole f ?_
    rw [← eq]
    apply clear.after
    unfold published
    rw [ram]
    exact publishPool hi idx
  have md : Frame Metadata (allocation m i (blockIndex x.regs[6] k) j b) published := by
    unfold allocation
    rw [← eq]
    exact now.model.storeBoth _ _
  have after := pointOfPick (u := u) own fs hi idx pick md live
  refine (ByteTrack.publishBlock safe ready saved st hd hi idx before after).weaken ?_
  rintro a ⟨piece,pc,mem⟩
  refine ⟨?_,by rw [mem]; exact pick⟩
  unfold allocation
  rw [← eq]
  exact now.publishReturn hi ordinary idx low hd piece pc mem

theorem GetBlock.byteTrack (pick : GetBlock i x.regs[6] k m r n) (hw : valid w)
    (safe : Away w K) (wr : Writer x s i) (more : k < x.regs[1].toNat)
    (cur : Current w x s i m y.ram) (h : ColdGuardWrite.Checked x s i k y.ram y)
    (own : Owned m) (fs : RamfsInv poolWords m) (live : p < (inoSize m u.val).toNat) :
    ByteTrack w C K (Point u p (inoId m u.val) (sample m y.ram u.val p)) n y
      (fun z => AtCopy w x s i k r z ∧ Picked i x.regs[6] k m y.ram r z.ram) := by
  cases pick with
  | present nz =>
    have eq := cur.blockEq wr more
    have nonzero : blockWord y.ram i x.regs[6] k ≠ 0 := fun e => nz (eq.symm.trans e)
    exact .done ⟨⟨cur,h.toPiece,h.pc.trans (ite_eq_right nonzero),nonzero⟩,.present nz⟩
  | fresh hole f =>
    exact ByteTrack.allocate hw safe cur h wr.stack wr.hi wr.ordinary (blockBound wr.room more)
      hole f own fs live

end Kernel.Proofs.Direct.SlotModel.RamfsWrite
