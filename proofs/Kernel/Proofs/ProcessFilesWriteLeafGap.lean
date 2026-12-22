import Kernel.Proofs.RunServiceRamfsWriteGap

namespace Kernel.Proofs.Direct.SlotModel.RamfsWrite
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open _root_.Kernel.Proofs.Direct.FsRun _root_.Kernel.Proofs.KernelObjects.Ramfs
open _root_.Kernel.Proofs.Direct.SlotModel.ColdGuardWrite
open _root_.Kernel.Proofs.Direct.SlotModel.StackCopy
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {x y : View} {s d a : Addr} {i n : Nat} {m r t : Ram}
  {w : InitialWorld} {C : Prop} {K : Addr → Prop}

abbrev PoolFrame := Frame c6iMetalLayout.ramfsPool.contains

structure Cleared (m r : Ram) (d : Addr) (n : Nat) : Prop where
  start : 0x100000000 ≤ d.toNat
  stop : d.toNat + n ≤ 47 * 2^30
  bytes : Bytes r d.toNat n (fun _ => 0)
  frame : Frame (fun p => c6iMetalLayout.ramfsPool.contains p ∧ ¬ Window d.toNat n p) m r

theorem Cleared.after (z : Cleared m r d n) (post : PoolFrame r t) : Cleared m t d n := by
  refine ⟨z.start,z.stop,z.bytes.frame post (by have := z.stop; omega) ?_,
    z.frame.trans (post.mono fun _ hp => hp.1)⟩
  intro p hp
  change 0x100000000 ≤ p.toNat ∧ p.toNat < 47 * 2^30
  have := z.start
  have := z.stop
  unfold Window at hp
  omega

theorem Cleared.ofCall (st : Stack s) (pre : PoolFrame m r) (span : PoolSpan w a d n)
    (zero : Bytes t d.toNat n (fun _ => 0))
    (fr : Frame (Direct.HighCopy.offCall s d n) r t) : Cleared m t d n := by
  refine ⟨by have := span.start; omega,span.stop,zero,
    (pre.mono fun _ hp => hp.1).trans (fr.mono ?_)⟩
  intro p hp
  have lo : 0x100000000 ≤ p.toNat := hp.1.1
  have := st.hi
  exact ⟨hp.2,by unfold Window; omega⟩

theorem stackPool (st : Stack s) (fr : Frame (fun p => ¬ Window s.toNat 136 p) m r) :
    PoolFrame m r := by
  apply fr.mono
  intro p hp
  have lo : 0x100000000 ≤ p.toNat := hp.1
  have := st.hi
  unfold Window
  omega

def Padded (x : View) (i : Nat) (r : Ram) : Prop :=
  if NeedsFill x i then Cleared x.ram r (fillPa x i) (fillSize x i)
  else PoolFrame x.ram r

theorem Padded.after (pad : Padded x i m) (fr : PoolFrame m r) : Padded x i r := by
  unfold Padded at *
  split at pad <;> rename_i h
  · rw [ite_eq_left h]
    exact pad.after fr
  · rw [ite_eq_right h]
    exact pad.trans fr

theorem inspectSkip (h : Limited x s y) (st : Stack s) (hi : i < 256)
    (room : x.regs[6].toNat + x.regs[1].toNat ≤ 0x800000)
    (arg : x.regs[7].setWidth 32 = BitVec.ofNat 32 i) (no : ¬ NeedsFill x i) :
    SCert (inspectCost x i) y (fun z => GapExit w x s i z ∧ z.ram = initial s x i) := by
  have start := Local.Kernel.Proofs.Direct.SlotModel.ColdGuardWrite.compareSize st hi h room arg
  unfold inspectCost
  by_cases short : x.regs[6].toNat ≤ fileEnd x i
  · rw [ite_eq_left short]
    exact start.weaken fun _ u =>
      ⟨GapExit.skip u.toGapRegs (u.pc.trans (ite_eq_left short)) u.ram no,u.ram⟩
  rw [ite_eq_right short]
  have gap := Nat.lt_of_not_ge short
  have mask : SCert 9 y (Masked x s i) := start.bind (m := 3) fun _ u =>
    Local.Kernel.Proofs.Direct.SlotModel.ColdGuardWrite.maskSize u gap
  by_cases aligned : fileEnd x i%4096 = 0
  · rw [ite_eq_left aligned]
    exact mask.weaken fun _ u =>
      ⟨GapExit.skip u.toGapRegs (u.pc.trans (ite_eq_left aligned)) u.ram no,u.ram⟩
  rw [ite_eq_right aligned]
  have idx : fileEnd x i/4096 < 2048 := by omega
  have loc : SCert 15 y (Located x s i) := mask.bind (m := 6) fun _ u =>
    Local.Kernel.Proofs.Direct.SlotModel.ColdGuardWrite.locateGap st hi u idx aligned
  have hole : finalBlock x i = 0 := Classical.byContradiction fun live => no ⟨gap,aligned,live⟩
  rw [ite_eq_left hole]
  exact loc.weaken fun _ u =>
    ⟨GapExit.skip u.toGapRegs (u.pc.trans (ite_eq_left hole)) u.ram no,u.ram⟩

theorem gapExact (hw : valid w) (safe : Away w K) (wr : Writer x s i)
    (old : ColdGuardWrite.State w x.ram) (fr : Frame Metadata m x.ram)
    (arg : x.regs[7].setWidth 32 = BitVec.ofNat 32 i) (h : Limited x s y) :
    Track w C K (gapCost m x.regs[6] i) y (fun z => GapExit w x s i z ∧ Padded x i z.ram) := by
  rw [gapCostEq wr fr]
  have init := stackPool wr.stack (initial_frame x i wr.stack)
  by_cases yes : NeedsFill x i
  · have start := Local.Kernel.Proofs.Direct.SlotModel.ColdGuardWrite.inspect
      (w := w) h wr.stack wr.hi wr.room arg old.boot.pool
    unfold Inspected at start
    rw [ite_eq_left yes] at start ⊢
    refine (fromStack safe start).bind fun t args => ?_
    have span := fillSpan old.boot.fs old.boot.key wr.hi wr.ordinary yes.1
      (gapIndex wr yes.1) yes.2.2
    have pool : Direct.HighCopy.PoolBacked t.ram := by
      rw [args.ram]
      exact old.pool.keep (initial_keep x i s)
    refine (writeFill hw safe args.pc args.sp wr.stack args.dst args.len args.src span pool).weaken
      fun z fill => ⟨GapExit.called args span fill,?_⟩
    rw [Padded,ite_eq_left yes]
    exact Cleared.ofCall wr.stack (by rw [args.ram]; exact init) span fill.filled fill.frame
  rw [ite_eq_right yes,Nat.add_zero]
  refine (fromStack safe (inspectSkip (w := w) h wr.stack wr.hi wr.room arg yes)).weaken
    fun z p => ⟨p.1,?_⟩
  rw [Padded,ite_eq_right yes,p.2]
  exact init

theorem startExact (safe : Away w K) (st : Stack s)
    (old : ColdGuardWrite.State w x.ram) (fr : Frame Metadata m x.ram)
    (fetch : memLoad x.ram (s+136) 64 = 0x20283e) (h : GapExit w x s i y)
    (pad : Padded x i y.ram) :
    Track w C K 13 y (fun z => Loop x s i 0 z ∧ Current w x s i m z.ram ∧ Padded x i z.ram) := by
  refine (fromStack safe (Local.Kernel.Proofs.Direct.SlotModel.ColdGuardWrite.prepare h st
    (h.state st old).layout)).weaken ?_
  rintro z ⟨pc,regs,mem⟩
  have after := setup_frame y.ram x i st
  have pf : Frame (offPool w s 136) x.ram z.ram := by
    rw [mem]
    exact (h.outside st).trans (after.mono fun _ hp => hp.1)
  have keep : ∀ p, (peek x.ram p).isSome → (peek z.ram p).isSome := by
    rw [mem]
    exact fun p hp => setup_keep _ _ _ _ _ (h.backed p hp)
  have records := offPool.records st pf
  refine ⟨⟨regs,pc,?_⟩,⟨old.frame records keep,Changed.pool pf keep,
    fr.trans (records.mono fun _ hp => TableBytes.records (.inl hp))⟩,?_⟩
  · rw [mem]
    exact setup_locals h st fetch
  · rw [mem]
    exact pad.after (stackPool st after)

end Kernel.Proofs.Direct.SlotModel.RamfsWrite
