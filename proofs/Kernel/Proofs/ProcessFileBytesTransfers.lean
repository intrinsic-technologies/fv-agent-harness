import Kernel.Proofs.ProcessFileBytesTrack
import Kernel.Proofs.ProcessFilesWriteLeafSequence

namespace Kernel.Proofs.Direct.SlotModel.RamfsWrite
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open _root_.Kernel.Proofs.Direct.FsRun _root_.Kernel.Proofs.KernelObjects.Ramfs
open _root_.Kernel.Proofs.Direct.SlotModel.ColdGuardWrite
open _root_.Kernel.Proofs.Direct.SlotModel.StackCopy
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

variable {w : InitialWorld} {C : Prop} {K : Addr → Prop} {P : Ram → Prop}
    {x y : View} {m a r : Ram} {s : Addr} {i k : Nat}

private theorem localFrame (st : Stack s)
    (fr : Frame (fun p => ¬ Window s.toNat 136 p) a r) :
    Frame (fun p => ¬ KStack p) a r := by
  apply fr.mono
  intro p hp win
  apply hp
  have := st.lo
  have := st.hi
  unfold Window at win
  unfold KStack
  omega

theorem ByteTrack.gap (hw : valid w) (safe : Away w K) (wr : Writer x s i)
    (old : ColdGuardWrite.State w x.ram) (fr : Frame Metadata m x.ram)
    (arg : x.regs[7].setWidth 32 = BitVec.ofNat 32 i) (h : Limited x s y)
    (before : ∀ t, Frame (fun p => ¬ KStack p) x.ram t → P t)
    (during : NeedsFill x i → ∀ t, Frame (Outside (fillPa x i) (fillSize x i)) x.ram t → P t) :
    ByteTrack w C K P (gapCost m x.regs[6] i) y (fun z => GapExit w x s i z ∧ Padded x i z.ram) := by
  rw [gapCostEq wr fr]
  have initialFr := initial_frame x i wr.stack
  have init := stackPool wr.stack initialFr
  have saved : Frame (fun p => ¬ KStack p) x.ram y.ram := by
    rw [h.ram]
    exact localFrame wr.stack (saved_frame x wr.stack)
  have startP := fun t (f : Frame (fun p => ¬ KStack p) y.ram t) => before t (saved.trans f)
  by_cases yes : NeedsFill x i
  · have start := Local.Kernel.Proofs.Direct.SlotModel.ColdGuardWrite.inspect
      (w := w) h wr.stack wr.hi wr.room arg old.boot.pool
    unfold Inspected at start
    rw [ite_eq_left yes] at start ⊢
    refine (ByteTrack.stack start safe.stack startP).bind fun t args => ?_
    have span := fillSpan old.boot.fs old.boot.key wr.hi wr.ordinary yes.1
      (gapIndex wr yes.1) yes.2.2
    have pool : Direct.HighCopy.PoolBacked t.ram := by
      rw [args.ram]
      exact old.pool.keep (initial_keep x i s)
    have keep : ∀ r, Frame (Outside (fillPa x i) (fillSize x i)) t.ram r → P r := by
      rw [args.ram]
      exact fun _ f => during yes _ (((localFrame wr.stack initialFr).mono Outside.stack).trans f)
    refine (ByteTrack.pool (Retain.fill hw safe args.pc args.sp wr.stack args.dst args.len
      args.src span pool) keep).weaken fun z fill => ⟨GapExit.called args span fill,?_⟩
    rw [Padded,ite_eq_left yes]
    exact Cleared.ofCall wr.stack (by rw [args.ram]; exact init) span fill.filled fill.frame
  rw [ite_eq_right yes,Nat.add_zero]
  refine (ByteTrack.stack (inspectSkip (w := w) h wr.stack wr.hi wr.room arg yes)
    safe.stack startP).weaken fun z p => ⟨p.1,?_⟩
  rw [Padded,ite_eq_right yes,p.2]
  exact init

theorem copiedOutside (st : Stack s) (cp : ColdGuardWrite.Copied w x s i k a r) :
    Frame (Outside (copyPa a i x.regs[6] k) (part x k)) a r := by
  intro p hp
  rcases hp with md | ⟨pool,off⟩
  · exact cp.records st p (TableBytes.records (.inl md))
  have := st.hi
  have lo : 0x100000000 ≤ p.toNat := pool.1
  exact cp.frame p ⟨off,by unfold Window; omega⟩

theorem ByteTrack.copy (hw : valid w) (safe : Away w K) (wr : Writer x s i)
    (more : k < x.regs[1].toNat) (h : AtCopy w x s i k m y)
    (holds : ∀ r, Frame (Outside (copyPa y.ram i x.regs[6] k) (part x k)) y.ram r → P r) :
    ByteTrack w C K P (copyCost (part x k)) y (fun z =>
      Loop x s i (k+part x k) z ∧ Current w x s i m z.ram ∧
      ColdGuardWrite.Copied w x s i k y.ram z.ram) := by
  have idx := blockBound wr.room more
  have span := copySpan h.state wr.hi wr.ordinary idx more h.nonzero
  obtain ⟨inp,sep⟩ := copySource wr.stack wr.buf wr.limit more
  unfold copyCost
  refine (ByteTrack.stack (Local.Kernel.Proofs.Direct.SlotModel.ColdGuardWrite.copyArgs
    h.piece h.pc wr.stack wr.hi idx h.state.boot.pool) safe.stack
    (fun _ f => holds _ (f.mono Outside.stack))).bind fun t args => ?_
  refine (ByteTrack.pool (Retain.copy hw safe args.pc args.sp wr.stack args.dst args.len args.src span
    (by rw [args.ram]; exact h.state.pool) inp (by rw [args.ram]; exact h.state.present)
    sep) (by rw [args.ram]; exact holds)).bind fun v cp => ?_
  have after := args.copied span cp
  have written := copiedOutside wr.stack after.copied
  refine (ByteTrack.stack (Local.Kernel.Proofs.Direct.SlotModel.ColdGuardWrite.advance
    after wr.stack h.piece.locals) safe.stack
    (fun _ f => holds _ (written.trans (f.mono Outside.stack)))).weaken ?_
  rintro z ⟨loop,copied⟩
  have records := copied.records wr.stack
  exact ⟨loop,⟨h.state.frame records copied.keep,h.changed.trans copied.changed,
    h.model.trans (records.mono fun _ hp => TableBytes.records (.inl hp))⟩,copied⟩

end Kernel.Proofs.Direct.SlotModel.RamfsWrite
