import Kernel.Proofs.ProcessFilesWriteLeafGap
import Kernel.Proofs.RunServiceRamfsWriteRounds

namespace Kernel.Proofs.Direct.SlotModel.RamfsWrite
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open _root_.Kernel.Proofs.Direct.FsRun _root_.Kernel.Proofs.KernelObjects.Ramfs
open _root_.Kernel.Proofs.Direct.SlotModel.ColdGuardWrite
open _root_.Kernel.Proofs.Direct.SlotModel.StackCopy
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

variable {x y : View} {s off : Addr} {i k j n u b : Nat} {m r a t : Ram}
  {w : InitialWorld} {C : Prop} {K : Addr → Prop}

inductive Picked (i : Nat) (off : Addr) (k : Nat) (m a : Ram) : Ram → Ram → Prop
  | present (nz : blockWord m i off k ≠ 0) : Picked i off k m a m a
  | fresh {u b : Nat} {t : Ram} (hole : blockWord m i off k = 0) (f : FreeAt m u b)
      (clear : Cleared a t (page (probeIdx m u) b) 4096) :
      Picked i off k m a (allocation m i (blockIndex off k) u b) t

theorem Picked.pick (pick : Picked i off k m a r t) : ∃ cost, GetBlock i off k m r cost := by
  cases pick with
  | present nz => exact ⟨_,.present nz⟩
  | fresh hole f _ => exact ⟨_,.fresh hole f⟩

inductive Sequence (w : InitialWorld) (x : View) (s : Addr) (i : Nat) :
    Ram → Nat → Ram → Ram → Nat → Ram → Prop
  | done {m a t : Ram} {k : Nat} (fr : PoolFrame a t) : Sequence w x s i m k a m k t
  | step {m a r t h q p : Ram} {k j : Nat} (more : k < x.regs[1].toNat)
      (pick : Picked i x.regs[6] k m a r t) (now : Current w x s i r t)
      (nz : blockWord t i x.regs[6] k ≠ 0) (copy : ColdGuardWrite.Copied w x s i k t h)
      (rest : Sequence w x s i r (k+part x k) h q j p) :
      Sequence w x s i m k a q j p

theorem markPool (hj : j < poolWords) : PoolFrame m (mark m j b) := by
  have := bitmapAddr_bounds (Nat.lt_trans hj pool_size.2.2)
  unfold mark
  refine Frame.afterWrite _ _ _ (Frame.afterWrite _ _ _ (Frame.refl _) (by omega) ?_)
    (by decide) ?_
  · intro p hp l h
    have lo : 0x100000000 ≤ p.toNat := hp.1
    omega
  · intro p hp l h
    have lo : 0x100000000 ≤ p.toNat := hp.1
    change p.toNat < 0x4292e8+64/8 at h
    omega

theorem publishPool (hi : i < 256) (idx : j < 2048) : PoolFrame m (publish m i j b) := by
  have := inodeAddr_bounds hi
  have := blkAddr_bounds hi idx
  refine Frame.afterWrite _ _ _ (Frame.refl _) (by omega) ?_
  intro p hp l h
  have lo : 0x100000000 ≤ p.toNat := hp.1
  omega

theorem allocateExact (hw : valid w) (safe : Away w K) (cur : Current w x s i m y.ram)
    (h : ColdGuardWrite.Checked x s i k y.ram y) (st : Stack s)
    (hi : i < 256) (ordinary : i ≠ 2) (idx : blockIndex x.regs[6] k < 2048)
    (hole : blockWord y.ram i x.regs[6] k = 0) (f : FreeAt m u b) :
    Track w C K (allocationCost u b) y (fun z =>
      AtCopy w x s i k (allocation m i (blockIndex x.regs[6] k) u b) z ∧
      Cleared y.ram z.ram (page (probeIdx m u) b) 4096) := by
  have old := scratch_state st cur.state
  have hint := old.boot.fs.hint.resolve_right (by decide)
  have next := f.frame (scratch_meta st cur.model) hint
  have hj : scanIdx y s u < poolWords := wordIdx_lt hint f.wordLt
  have eq : scanIdx y s u = probeIdx m u := probeFrame (scratch_meta st cur.model)
  have hd : 64*scanIdx y s u + b < 64*poolWords := by have := f.bitLt; omega
  obtain ⟨low,span⟩ := freePage old f.wordLt f.bitLt next.clear
  unfold allocation allocationCost
  rw [← eq]
  refine (fromStack safe (found h st cur.state hole cur.model f)).bind ?_
  rintro v ⟨c,mask⟩
  refine (prepareZero safe c mask hj).bind fun t args => ?_
  have pool : Direct.HighCopy.PoolBacked t.ram := by
    rw [args.ram]
    exact (markState old hj).pool
  refine (writeZero hw safe args.ip args.sp st args.di span pool).bind fun z zero => ?_
  have pre : PoolFrame y.ram t.ram := by
    rw [args.ram]
    exact (stackPool st (scratch_frame y st)).trans (markPool hj)
  have clear := Cleared.ofCall st pre span zero.cleared zero.frame
  obtain ⟨now,saved⟩ := cur.zeroReturn h.toPiece st hj args span zero
  refine (fromStack safe (restoreBlock args h.toPiece zero saved st)).bind ?_
  rintro q ⟨ready,ram⟩
  rw [← ram] at saved now
  refine (publishBlock safe ready saved st hd hi idx).weaken ?_
  rintro a ⟨piece,pc,mem⟩
  refine ⟨now.publishReturn hi ordinary idx low hd piece pc mem,clear.after ?_⟩
  rw [mem,ram]
  exact publishPool hi idx

theorem GetBlock.trackExact (pick : GetBlock i x.regs[6] k m r n) (hw : valid w)
    (safe : Away w K) (wr : Writer x s i) (more : k < x.regs[1].toNat)
    (cur : Current w x s i m y.ram) (h : ColdGuardWrite.Checked x s i k y.ram y) :
    Track w C K n y (fun z => AtCopy w x s i k r z ∧ Picked i x.regs[6] k m y.ram r z.ram) := by
  have eq := cur.blockEq wr more
  cases pick with
  | present nz =>
    have live : blockWord y.ram i x.regs[6] k ≠ 0 := fun e => nz (eq.symm.trans e)
    exact .done ⟨⟨cur,h.toPiece,h.pc.trans (ite_eq_right live),live⟩,.present nz⟩
  | fresh hole f =>
    exact (allocateExact hw safe cur h wr.stack wr.hi wr.ordinary (blockBound wr.room more)
      (eq.trans hole) f).weaken fun _ p => ⟨p.1,.fresh hole f p.2⟩

theorem copyExact (hw : valid w) (safe : Away w K) (wr : Writer x s i)
    (more : k < x.regs[1].toNat) (h : AtCopy w x s i k m y) :
    Track w C K (copyCost (part x k)) y (fun z =>
      Loop x s i (k+part x k) z ∧ Current w x s i m z.ram ∧
      ColdGuardWrite.Copied w x s i k y.ram z.ram) := by
  have idx := blockBound wr.room more
  have span := copySpan h.state wr.hi wr.ordinary idx more h.nonzero
  obtain ⟨inp,sep⟩ := copySource wr.stack wr.buf wr.limit more
  unfold copyCost
  refine (fromStack safe (Local.Kernel.Proofs.Direct.SlotModel.ColdGuardWrite.copyArgs
    h.piece h.pc wr.stack wr.hi idx h.state.boot.pool)).bind fun t args => ?_
  refine (writeCopy hw safe args.pc args.sp wr.stack args.dst args.len args.src span
    (by rw [args.ram]; exact h.state.pool) inp (by rw [args.ram]; exact h.state.present)
    sep).bind fun v cp => ?_
  have after := args.copied span cp
  refine (fromStack safe (Local.Kernel.Proofs.Direct.SlotModel.ColdGuardWrite.advance
    after wr.stack h.piece.locals)).weaken ?_
  rintro z ⟨loop,copied⟩
  have records := copied.records wr.stack
  exact ⟨loop,⟨h.state.frame records copied.keep,h.changed.trans copied.changed,
    h.model.trans (records.mono fun _ hp => TableBytes.records (.inl hp))⟩,copied⟩

theorem nextExact (safe : Away w K) (wr : Writer x s i) (more : k < x.regs[1].toNat)
    (loop : Loop x s i k y) (cur : Current w x s i m y.ram) :
    Track w C K 16 y (fun z => Current w x s i m z.ram ∧
      ColdGuardWrite.Checked x s i k z.ram z ∧ z.ram = y.ram) := by
  refine (fromStack safe (Local.Kernel.Proofs.Direct.SlotModel.ColdGuardWrite.chunk
    loop wr.stack wr.hi wr.room more)).weaken fun z h => ?_
  rw [h.ram]
  exact ⟨cur,h,rfl⟩

theorem Rounds.trackExact (path : Rounds i x.regs[6] x.regs[1] m k r j n)
    (hw : valid w) (safe : Away w K) (wr : Writer x s i)
    (loop : Loop x s i k y) (cur : Current w x s i m y.ram) :
    Track w C K n y (fun z => Ended w x s i j r z ∧ Sequence w x s i m k y.ram r j z.ram) := by
  induction path generalizing y with
  | complete done =>
    refine (fromStack safe (Local.Kernel.Proofs.Direct.SlotModel.ColdGuardWrite.loop_test
      loop (Nat.le_of_eq done))).weaken ?_
    rintro z ⟨test,mem⟩
    refine ⟨⟨by rw [mem]; exact cur,test.toLoopRegs,
      test.pc.trans (ite_eq_left (Nat.le_of_eq done.symm)),by rw [mem]; exact loop.locals⟩,
      .done ?_⟩
    rw [mem]
    exact Frame.refl _
  | short more hole full =>
    refine (nextExact safe wr more loop cur).bind ?_
    rintro t ⟨now,h,eq⟩
    refine (fromStack safe (noFree h wr.stack now.state ((now.blockEq wr more).trans hole)
      now.model full)).weaken ?_
    rintro z ⟨pc,regs,mem⟩
    refine ⟨⟨?_,regs,pc,?_⟩,.done ?_⟩
    · rw [mem]
      exact ⟨scratch_state wr.stack now.state,now.changed.trans (scratch_changed t wr.stack),
        scratch_meta wr.stack now.model⟩
    · rw [mem]
      exact scratch_locals wr.stack h.locals
    · rw [mem,← eq]
      exact stackPool wr.stack (scratch_frame t wr.stack)
  | step more pick _ ih =>
    refine (nextExact safe wr more loop cur).bind ?_
    rintro t ⟨now,h,eq⟩
    refine (pick.trackExact hw safe wr more now h).bind ?_
    rintro v ⟨ready,got⟩
    refine (copyExact hw safe wr more ready).bind ?_
    rintro z ⟨again,post,copy⟩
    rw [eq] at got
    exact (ih again post).weaken fun _ p =>
      ⟨p.1,.step more got ready.toCurrent ready.nonzero copy p.2⟩

end Kernel.Proofs.Direct.SlotModel.RamfsWrite
