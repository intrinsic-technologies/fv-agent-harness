import Kernel.Proofs.RunServiceRamfsWriteAllocPublish

namespace Kernel.Proofs.Direct.SlotModel.RamfsWrite
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open _root_.Kernel.Proofs.Direct.FsRun _root_.Kernel.Proofs.KernelObjects.Ramfs
open _root_.Kernel.Proofs.Direct.SlotModel.ColdGuardWrite
open _root_.Kernel.Proofs.Direct.SlotModel.StackCopy
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {x y z t : View} {s : Addr} {i k j u b : Nat} {m r : Ram}
  {w : InitialWorld} {C : Prop} {K : Addr → Prop}

structure Current (w : InitialWorld) (x : View) (s : Addr) (i : Nat) (m r : Ram) : Prop where
  state : ColdGuardWrite.State w r
  changed : Changed w s i x.ram r
  model : Frame Metadata m r

structure AtCopy (w : InitialWorld) (x : View) (s : Addr) (i k : Nat) (m : Ram) (v : View) :
    Prop extends Current w x s i m v.ram where
  piece : Piece x s i k v
  pc : v.pc = 0x203580
  nonzero : blockWord v.ram i x.regs[6] k ≠ 0

def allocation (m : Ram) (i idx u b : Nat) : Ram :=
  publish (mark m (probeIdx m u) b) i idx (64*probeIdx m u+b)

def allocationCost (u b : Nat) : Nat := (8+(16*u+(9+(5+(8*b+4)))))+(10+(2061+(11+11)))

theorem Current.zeroReturn (cur : Current w x s i m y.ram) (src : Piece x s i k y)
    (st : Stack s) (hj : j < poolWords) (h : ZeroArgs y s j b t)
    (span : PoolSpan w (kva (page j b)) (page j b) 4096)
    (zero : Direct.HighCopy.Zeroed s 0x2036ee (kva (page j b)) (page j b) t z) :
    Current w x s i (mark m j b) z.ram ∧ SavedCursor x s i k z.ram := by
  have pf := pool_frame span zero.frame
  have records := offPool.records st pf
  have old : ColdGuardWrite.State w t.ram := by
    rw [h.ram]
    exact markState (scratch_state st cur.state) hj
  have ch : Changed w s i t.ram z.ram := by
    refine Changed.pool (pf.mono ?_) zero.keep
    intro p hp
    refine ⟨fun hit => hp.1 ?_,hp.2⟩
    unfold Window at hit ⊢
    omega
  refine ⟨⟨old.frame records zero.keep,cur.changed.trans ((scratch_changed y st).trans ?_),
    Frame.trans ?_ (records.mono fun _ hp => TableBytes.records (.inl hp))⟩,?_⟩
  · refine Changed.trans ?_ ch
    rw [h.ram]
    exact markChanged hj
  · rw [h.ram]
    exact markFrame (scratch_meta st cur.model) hj
  · apply savedCursor src st
    refine Frame.trans ?_ (pf.mono ?_)
    · rw [h.ram]
      exact markStack st hj
    · intro p hp
      have := st.hi
      unfold Window at hp
      unfold offPool Window HighCopy.PoolLog
      omega

theorem Current.publishReturn (cur : Current w x s i m r)
    (hi : i < 256) (ordinary : i ≠ 2) (idx : blockIndex x.regs[6] k < 2048)
    {d : Nat} (low : keyPages w ≤ d) (hd : d < 64*poolWords)
    (piece : Piece x s i k z) (pc : z.pc = 0x203580)
    (mem : z.ram = publish r i (blockIndex x.regs[6] k) d) :
    AtCopy w x s i k (publish m i (blockIndex x.regs[6] k) d) z := by
  refine ⟨⟨?_,?_,?_⟩,piece,pc,?_⟩
  · rw [mem]
    exact publishState cur.state hi ordinary idx low hd
  · rw [mem]
    exact cur.changed.trans (Changed.block hi idx _)
  · rw [mem]
    exact cur.model.storeBoth _ _
  · rw [mem]
    exact publishNonzero hd _ _ _

theorem allocate (hw : valid w) (safe : Away w K) (cur : Current w x s i m y.ram)
    (h : ColdGuardWrite.Checked x s i k y.ram y) (st : Stack s)
    (hi : i < 256) (ordinary : i ≠ 2) (idx : blockIndex x.regs[6] k < 2048)
    (hole : blockWord y.ram i x.regs[6] k = 0) (f : FreeAt m u b) :
    Track w C K (allocationCost u b) y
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
  refine (fromStack safe (found h st cur.state hole cur.model f)).bind ?_
  rintro v ⟨c,mask⟩
  refine (prepareZero safe c mask hj).bind fun t args => ?_
  have pool : Direct.HighCopy.PoolBacked t.ram := by
    rw [args.ram]
    exact (markState old hj).pool
  refine (writeZero hw safe args.ip args.sp st args.di span pool).bind fun z zero => ?_
  obtain ⟨now,saved⟩ := cur.zeroReturn h.toPiece st hj args span zero
  refine (fromStack safe (restoreBlock args h.toPiece zero saved st)).bind ?_
  rintro q ⟨ready,ram⟩
  rw [← ram] at saved now
  refine (publishBlock safe ready saved st hd hi idx).weaken ?_
  rintro a ⟨piece,pc,mem⟩
  exact now.publishReturn hi ordinary idx low hd piece pc mem

end Kernel.Proofs.Direct.SlotModel.RamfsWrite
