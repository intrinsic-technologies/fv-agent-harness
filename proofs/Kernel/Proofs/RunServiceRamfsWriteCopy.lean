import Kernel.Proofs.RunServiceRamfsWriteAllocate

namespace Kernel.Proofs.Direct.SlotModel.RamfsWrite
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open _root_.Kernel.Proofs.Direct.FsRun _root_.Kernel.Proofs.KernelObjects.Ramfs
open _root_.Kernel.Proofs.Direct.SlotModel.ColdGuardWrite
open _root_.Kernel.Proofs.Direct.SlotModel.StackCopy
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {x y z : View} {s off len : Addr} {i k j n : Nat} {m r : Ram}
  {w : InitialWorld} {C : Prop} {K : Addr → Prop}

structure Writer (x : View) (s : Addr) (i : Nat) : Prop where
  stack : Stack s
  hi : i < 256
  ordinary : i ≠ 2
  room : x.regs[6].toNat + x.regs[1].toNat ≤ 0x800000
  buf : x.regs[2] = 0x629980
  limit : x.regs[1].toNat ≤ 4096

structure Ended (w : InitialWorld) (x : View) (s : Addr) (i k : Nat) (m : Ram) (v : View) :
    Prop extends Current w x s i m v.ram where
  regs : LoopRegs x s k v
  pc : v.pc = 0x203771
  locals : Locals x s i v.ram

theorem modelSlot (fr : Frame Metadata m r) (hi : i < 256) (idx : j < 2048) :
    inoBlk r i j = inoBlk m i j := by
  have := inodeAddr_bounds hi
  have := blkAddr_bounds hi idx
  apply fr.load
  exact ⟨by omega,by omega,fun _ _ _ => .inr (by omega)⟩

theorem Current.blockEq (cur : Current w x s i m y.ram) (a : Writer x s i)
    (more : k < x.regs[1].toNat) :
    blockWord y.ram i x.regs[6] k = blockWord m i x.regs[6] k :=
  modelSlot cur.model a.hi (blockBound a.room more)

inductive GetBlock (i : Nat) (off : Addr) (k : Nat) (m : Ram) : Ram → Nat → Prop
  | present (nz : blockWord m i off k ≠ 0) : GetBlock i off k m m 0
  | fresh {u b : Nat} (hole : blockWord m i off k = 0) (f : FreeAt m u b) :
      GetBlock i off k m (allocation m i (blockIndex off k) u b) (allocationCost u b)

theorem getBlock (m : Ram) (i : Nat) (off : Addr) (k : Nat) :
    (blockWord m i off k = 0 ∧ AllFull m) ∨ ∃ r n, GetBlock i off k m r n := by
  by_cases hole : blockWord m i off k = 0
  · rcases search m with full | ⟨u,b,f⟩
    · exact .inl ⟨hole,full⟩
    exact .inr ⟨_,_,.fresh hole f⟩
  exact .inr ⟨m,0,.present hole⟩

theorem GetBlock.track (pick : GetBlock i x.regs[6] k m r n) (hw : valid w)
    (safe : Away w K) (a : Writer x s i) (more : k < x.regs[1].toNat)
    (cur : Current w x s i m y.ram) (h : ColdGuardWrite.Checked x s i k y.ram y) :
    Track w C K n y (AtCopy w x s i k r) := by
  have eq := cur.blockEq a more
  cases pick with
  | present nz =>
    have live : blockWord y.ram i x.regs[6] k ≠ 0 := fun e => nz (eq.symm.trans e)
    exact .done ⟨cur,h.toPiece,h.pc.trans (ite_eq_right live),live⟩
  | fresh hole f =>
    exact allocate hw safe cur h a.stack a.hi a.ordinary (blockBound a.room more)
      (eq.trans hole) f

theorem endFull (safe : Away w K) (a : Writer x s i) (more : k < x.regs[1].toNat)
    (cur : Current w x s i m y.ram) (h : ColdGuardWrite.Checked x s i k y.ram y)
    (hole : blockWord m i x.regs[6] k = 0) (full : AllFull m) :
    Track w C K (8+(16*poolWords+15)) y (Ended w x s i k m) := by
  refine (fromStack safe (noFree h a.stack cur.state ((cur.blockEq a more).trans hole)
    cur.model full)).weaken ?_
  rintro t ⟨pc,regs,mem⟩
  refine ⟨?_,regs,pc,?_⟩
  · rw [mem]
    exact ⟨scratch_state a.stack cur.state,cur.changed.trans (scratch_changed y a.stack),
      scratch_meta a.stack cur.model⟩
  · rw [mem]
    exact scratch_locals a.stack h.locals

def copyCost (n : Nat) := 14+((1+Direct.HighCopy.cost n)+4)

theorem copyChunk (hw : valid w) (safe : Away w K) (a : Writer x s i)
    (more : k < x.regs[1].toNat) (h : AtCopy w x s i k m y) :
    Track w C K (copyCost (part x k)) y (fun z =>
      Loop x s i (k+part x k) z ∧ Current w x s i m z.ram) := by
  have idx := blockBound a.room more
  have span := copySpan h.state a.hi a.ordinary idx more h.nonzero
  obtain ⟨inp,sep⟩ := copySource a.stack a.buf a.limit more
  unfold copyCost
  refine (fromStack safe (Local.Kernel.Proofs.Direct.SlotModel.ColdGuardWrite.copyArgs
    h.piece h.pc a.stack a.hi idx h.state.boot.pool)).bind fun t args => ?_
  refine (writeCopy hw safe args.pc args.sp a.stack args.dst args.len args.src span
    (by rw [args.ram]; exact h.state.pool) inp (by rw [args.ram]; exact h.state.present)
    sep).bind fun v cp => ?_
  have after := args.copied span cp
  refine (fromStack safe (Local.Kernel.Proofs.Direct.SlotModel.ColdGuardWrite.advance
    after a.stack h.piece.locals)).weaken ?_
  rintro z ⟨loop,copied⟩
  have records := copied.records a.stack
  exact ⟨loop,h.state.frame records copied.keep,h.changed.trans copied.changed,
    h.model.trans (records.mono fun _ hp => TableBytes.records (.inl hp))⟩

end Kernel.Proofs.Direct.SlotModel.RamfsWrite
