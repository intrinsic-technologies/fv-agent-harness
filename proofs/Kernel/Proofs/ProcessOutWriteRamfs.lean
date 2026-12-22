import Kernel.Proofs.ProcessOutWritePool

namespace Kernel.Proofs.Direct.SlotModel.RamfsWrite.Outside
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open _root_.Kernel.Proofs.Direct.FsRun _root_.Kernel.Proofs.KernelObjects.Ramfs
open _root_.Kernel.Proofs.Direct.SlotModel.ColdGuardWrite
open _root_.Kernel.Proofs.Direct.SlotModel.StackCopy
open _root_.Kernel.Proofs.Direct.ProcessOutside.Write (Keep)
open _root_.Kernel.Proofs.OutsidePool.Kernel.Proofs.Direct.SlotModel.RamfsWrite
  renaming fromStack → stackStep
open _root_.Kernel.Proofs.OutsidePool.Kernel.Proofs.Direct.SlotModel.RamfsWrite
  renaming prepareZero → beforeZero
open _root_.Kernel.Proofs.OutsidePool.Kernel.Proofs.Direct.SlotModel.RamfsWrite
  renaming writeZero → zeroPage
open _root_.Kernel.Proofs.OutsidePool.Kernel.Proofs.Direct.SlotModel.RamfsWrite
  renaming gapTrack → fillGap
open _root_.Kernel.Proofs.OutsidePool.Kernel.Proofs.Direct.SlotModel.RamfsWrite
  renaming startRounds → startLoopAt
open _root_.Kernel.Proofs.OutsidePool.Kernel.Proofs.Direct.SlotModel.RamfsWrite
  renaming nextChunk → chunkStep
open _root_.Kernel.Proofs.OutsidePool.Kernel.Proofs.Direct.SlotModel.RamfsWrite
  renaming endLoop → doneStep
open _root_.Kernel.Proofs.OutsidePool.Kernel.Proofs.Direct.SlotModel.RamfsWrite
  renaming endFull → fullStep
open _root_.Kernel.Proofs.OutsidePool.Kernel.Proofs.Direct.SlotModel.RamfsWrite
  renaming copyChunk → copyOutsideChunk
open _root_.Kernel.Proofs.OutsidePool.Kernel.Proofs.Direct.SlotModel.RamfsWrite
  renaming returnCount → popCount
open _root_.Kernel.Proofs.OutsidePool.Kernel.Proofs.Direct.SlotModel.RamfsWrite
  renaming returnValue → popValue
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {x y z t : View} {s off len : Addr} {i k j d u b n : Nat} {m r : Ram}
  {w : InitialWorld} {C : Prop}

theorem blockStore (lowInode : 4 ≤ i) (h : ReadyBlock x s k d 0x20374c t)
    (ptr : t.regs[1] = blkAddr i (blockIndex x.regs[6] k))
    (val : t.regs[0].setWidth 32 = blockEntry d)
    (hi : i < 256) (idx : blockIndex x.regs[6] k < 2048) :
    Track w C Keep 1 t (fun v => ReadyBlock x s k d 0x20374e v ∧
      v.ram = publish t.ram i (blockIndex x.regs[6] k) d) := by
  have := inodeAddr_bounds hi
  have := blkAddr_bounds hi idx
  apply HighCert.ATrackTP.atPc h.pc
  refine HighCert.ATrackTP.issue ip20374c rfl ?_ ?_
    (tame_auto ip20374c rfl mxField_rfl) (fun _ => ?_)
  · direct_regs [Form.store32,ptr]
    exact metaArea (by omega) (by omega)
  · intro sample
    direct_regs [Form.store32,ptr]
    apply SysTransition.storeOK
    intro j hj
    have := addr_sum (blkAddr i (blockIndex x.regs[6] k)) j (by omega)
    exact Keep.inode lowInode hi (by omega) (by omega) (.inr (by omega))
  direct_regs [Form.store32,ptr,val]
  exact .done ⟨⟨⟨h.sp,h.bp,h.offset,h.count,h.limit,h.upper⟩,rfl,h.dx,h.bx,h.len⟩,rfl⟩

theorem commitBlock (safe : Scratch w Keep) (lowInode : 4 ≤ i) (h : ReadyBlock x s k d 0x203740 z)
    (saved : SavedCursor x s i k z.ram) (st : Stack s) (hd : d < 64*poolWords)
    (hi : i < 256) (idx : blockIndex x.regs[6] k < 2048) :
    Track w C Keep 11 z (fun v => Piece x s i k v ∧ v.pc = 0x203580 ∧
      v.ram = publish z.ram i (blockIndex x.regs[6] k) d) := by
  refine (stackStep safe (publishArgs h saved st hd)).bind (k := 7) ?_
  rintro t ⟨ready,ptr,val,ram⟩
  refine (blockStore lowInode ready ptr val hi idx).bind (k := 6) ?_
  rintro v ⟨after,mem⟩
  rw [ram] at mem
  rw [← mem]
  exact stackStep safe (reloadCopy after (by rw [mem]; exact saved.afterBlock st hi idx _) st hd)

theorem allocateBlock (hw : valid w) (safe : Scratch w Keep) (lowInode : 4 ≤ i) (cur : Current w x s i m y.ram)
    (h : ColdGuardWrite.Checked x s i k y.ram y) (st : Stack s)
    (hi : i < 256) (ordinary : i ≠ 2) (idx : blockIndex x.regs[6] k < 2048)
    (hole : blockWord y.ram i x.regs[6] k = 0) (f : FreeAt m u b) :
    Track w C Keep (allocationCost u b) y
      (AtCopy w x s i k (allocation m i (blockIndex x.regs[6] k) u b)) := by
  have old := scratch_state st cur.state
  have hint := old.boot.fs.hint.resolve_right (by decide)
  have next := f.frame (scratch_meta st cur.model) hint
  have hj : scanIdx y s u < poolWords := wordIdx_lt hint f.wordLt
  have eq : scanIdx y s u = probeIdx m u := probeFrame (scratch_meta st cur.model)
  have hd : 64*scanIdx y s u + b < 64*poolWords := by have := f.bitLt; omega
  obtain ⟨low,span⟩ := freePage old f.wordLt f.bitLt next.clear
  unfold allocation allocationCost
  rw [← eq]
  refine (stackStep safe (found h st cur.state hole cur.model f)).bind ?_
  rintro v ⟨c,mask⟩
  refine (beforeZero safe c mask hj).bind fun t args => ?_
  have pool : Direct.HighCopy.PoolBacked t.ram := by
    rw [args.ram]
    exact (markState old hj).pool
  refine (zeroPage hw safe args.ip args.sp st args.di span pool).bind fun z zero => ?_
  obtain ⟨now,saved⟩ := cur.zeroReturn h.toPiece st hj args span zero
  refine (stackStep safe (restoreBlock args h.toPiece zero saved st)).bind ?_
  rintro q ⟨ready,ram⟩
  rw [← ram] at saved now
  refine (commitBlock safe lowInode ready saved st hd hi idx).weaken ?_
  rintro a ⟨piece,pc,mem⟩
  exact now.publishReturn hi ordinary idx low hd piece pc mem

theorem blockTrack (pick : GetBlock i x.regs[6] k m r n) (hw : valid w)
    (safe : Scratch w Keep) (lowInode : 4 ≤ i) (a : Writer x s i) (more : k < x.regs[1].toNat)
    (cur : Current w x s i m y.ram) (h : ColdGuardWrite.Checked x s i k y.ram y) :
    Track w C Keep n y (AtCopy w x s i k r) := by
  have eq := cur.blockEq a more
  cases pick with
  | present nz =>
    have live : blockWord y.ram i x.regs[6] k ≠ 0 := fun e => nz (eq.symm.trans e)
    exact .done ⟨cur,h.toPiece,h.pc.trans (ite_eq_right live),live⟩
  | fresh hole f =>
    exact allocateBlock hw safe lowInode cur h a.stack a.hi a.ordinary (blockBound a.room more)
      (eq.trans hole) f

theorem roundsTrack (path : Rounds i x.regs[6] x.regs[1] m k r j n)
    (hw : valid w) (safe : Scratch w Keep) (lowInode : 4 ≤ i) (a : Writer x s i)
    (loop : Loop x s i k y) (cur : Current w x s i m y.ram) :
    Track w C Keep n y (Ended w x s i j r) := by
  induction path generalizing y with
  | complete done => exact doneStep safe loop cur done
  | short more hole full =>
    refine (chunkStep safe a more loop cur).bind ?_
    rintro t ⟨now,h⟩
    exact fullStep safe a more now h hole full
  | step more pick _ ih =>
    refine (chunkStep safe a more loop cur).bind ?_
    rintro t ⟨now,h⟩
    refine (blockTrack pick hw safe lowInode a more now h).bind fun v ready => ?_
    refine (copyOutsideChunk hw safe a more ready).bind ?_
    rintro z ⟨again,post⟩
    exact ih again post

theorem sizeStore (safe : Scratch w Keep) (lowInode : 4 ≤ i) (a : Writer x s i) (fit : k ≤ x.regs[1].toNat)
    (h : SizeRegs x s i k m y) (pc : y.pc = 0x203789) (words : Words x s y.ram)
    (cur : Current w x s i m y.ram) :
    Track w C Keep 10 y (ColdGuardWrite.Exit w x s i (bump k)) := by
  have room := a.room
  have bound : (x.regs[6]+bump k).toNat ≤ 0x800000 := by
    unfold bump
    rw [addr_sum _ _ (by omega)]
    omega
  have := inodeAddr_bounds a.hi
  have addr : (inodeAddr i + 8).toNat = (inodeAddr i).toNat+8 :=
    fieldAddr_toNat a.hi (c := 8) (by decide)
  refine store64 (n := 9) (a := inodeAddr i + 8) (next := 0x20378c)
    ip203789 (tame_auto ip203789 rfl mxField_rfl) pc rfl ?_ h.bx (by omega) (by omega) ?_ ?_
  · direct_regs [h.ax]
  · intro p _ _
    exact Keep.inode lowInode a.hi (by omega) (by omega) (.inl (by omega))
  refine popCount safe rfl ⟨h.sp,h.count,h.upper⟩ a.stack ?_
    (cur.state.size a.hi a.ordinary _ bound) (cur.changed.trans (Changed.size a.hi _))
  have := a.stack.lo
  apply words.frame a.stack
  refine Frame.afterWrite _ _ _ (Frame.refl _) (by omega) ?_
  intro p hp _ _
  unfold Window at hp
  omega

theorem finishAt (safe : Scratch w Keep) (lowInode : 4 ≤ i) (a : Writer x s i) (fit : k ≤ x.regs[1].toNat)
    (h : Ended w x s i k m y) :
    Track w C Keep (endCost m i x.regs[6] k) y (ColdGuardWrite.Exit w x s i (endValue k)) := by
  unfold endCost endValue
  refine (stackStep safe (testCount h.regs h.pc)).bind ?_
  rintro t ⟨regs,mem,pc,ax⟩
  have loc := h.locals
  have cur := h.toCurrent
  rw [← mem] at loc cur
  by_cases zero : bump k = 0
  · rw [ite_eq_left zero,ite_eq_left zero]
    exact popValue safe (pc.trans (ite_eq_left zero)) regs.sp a.stack ax loc.words
      regs.upper cur.state cur.changed
  rw [ite_eq_right zero,ite_eq_right zero]
  refine (stackStep safe (testSize a regs (pc.trans (ite_eq_right zero)) loc cur.model)).bind ?_
  rintro z ⟨size,ram⟩
  rw [← ram] at cur loc
  by_cases small : (x.regs[6]+bump k).toNat ≤ (inoSize m i).toNat
  · rw [ite_eq_left small]
    exact popCount safe (size.pc.trans (ite_eq_left small)) size.toCountRegs
      a.stack loc.words cur.state cur.changed
  rw [ite_eq_right small]
  exact sizeStore safe lowInode a fit size (size.pc.trans (ite_eq_right small)) loc.words cur

theorem within (hw : valid w) (safe : Scratch w Keep) (lowInode : 4 ≤ i)
    (h : Start w s i m off len x) (limited : Limited x s y)
    (room : off.toNat + len.toNat ≤ 0x800000)
    (path : Rounds i off len m 0 r k n) (fit : k ≤ len.toNat) :
    Track w C Keep (gapCost m off i + (13+(n+endCost r i off k))) y
      (ColdGuardWrite.Exit w x s i (endValue k)) := by
  rw [← h.pos,← h.length] at room path
  rw [← h.length] at fit
  rw [← h.pos]
  have a : Writer x s i := ⟨h.stack,h.hi,h.ordinary,room,h.buf,h.limit⟩
  refine (fillGap hw safe a h.state h.model h.arg limited).bind fun v gap => ?_
  refine (startLoopAt safe h.stack h.state h.model h.fetch gap).bind ?_
  rintro z ⟨loop,cur⟩
  exact (roundsTrack path hw safe lowInode a loop cur).bind fun _ stop => finishAt safe lowInode a fit stop

theorem run (hw : valid w) (safe : Scratch w Keep) (C : Prop)
    (s : Addr) (i : Nat) (lowInode : 4 ≤ i) (m : Ram) (off len : Addr) :
    ∃ n v, 0 < n ∧ ∀ x, Start w s i m off len x →
      Track w C Keep n x (ColdGuardWrite.Exit w x s i v) := by
  have pos := firstPositive off len
  by_cases empty : len = 0
  · refine ⟨_,0,pos,fun x h => ?_⟩
    have check := _root_.Kernel.Proofs.OutsidePool.Kernel.Proofs.Direct.SlotModel.RamfsWrite.Start.check (C := C) h safe
    rw [ite_eq_left empty] at check
    exact check
  by_cases large : 0x800000 < off.toNat + len.toNat
  · refine ⟨_,noSpace,pos,fun x h => ?_⟩
    have check := _root_.Kernel.Proofs.OutsidePool.Kernel.Proofs.Direct.SlotModel.RamfsWrite.Start.check (C := C) h safe
    rw [ite_eq_right empty,ite_eq_left large] at check
    exact check
  obtain ⟨r,k,n,fit,path⟩ := rounds i off len m 0 (Nat.zero_le _)
  refine ⟨firstCost off len + (gapCost m off i + (13+(n+endCost r i off k))),
    endValue k,by omega,fun x h => ?_⟩
  have check := _root_.Kernel.Proofs.OutsidePool.Kernel.Proofs.Direct.SlotModel.RamfsWrite.Start.check (C := C) h safe
  rw [ite_eq_right empty,ite_eq_right large] at check
  exact check.bind fun _ limited => within hw safe lowInode h limited (Nat.le_of_not_lt large) path fit

end Kernel.Proofs.Direct.SlotModel.RamfsWrite.Outside
