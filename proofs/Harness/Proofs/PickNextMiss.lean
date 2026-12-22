import Harness.Proofs.IdlePollOps
import Harness.Proofs.PickNext
import Harness.Proofs.ScheduleLoadFrame
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.Low
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax
open X86.Machine.Bindings.PhysicalAccess
variable {s t : Cpu} {root a x : BitVec 64} {m : Uart.Bus} {n : Nat}
open Harness.Spec.Runtime Kernel.Spec.PinnedKernel Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
variable {p q : Word} {r : KernelRun} {bs : List UInt8} {i : Nat}
open Device
variable {k : Nat} {v : BitVec n} {bus : Device.Bus}
open Pipes Loop
variable {l u : Nat} {sp ret w : Word} {d : BitVec 5} {slot : Fin 16}

namespace Sched
variable {cur old : Option Slot} {j stop : Nat} {nxt : Slot} {rv : Word}

def retryCallOffset (sw : Bool) : Nat := if sw then 20 else 16

def retryRetOffset (sw : Bool) : Nat := if sw then 28 else 15

def CallbackAt (r : KernelRun) (u : Nat) (root : Word) (s : Slot) (rv : Word)
    (Post : Nat → Nat → Prop := fun _ _ => True) : Prop :=
  ∀ ⦃sp⦄, Here r u root 0x208280 →
    R r u 7 = proc s → R r u 4 = sp → Room sp 152 →
    Contains (M r u) sp 0x20858a → D r u (field s 688) 32 = 2 →
    ∃ l, Retried r u l root sp s rv ∧ Post u l

def MissScan (r : KernelRun) (cur : Option Slot) (K : Nat → Prop) : Nat → Nat → Prop
  | 0, k => K k
  | rem + 1, k =>
      let j := 15 - rem
      let s := candidate cur j
      let sw := serviceSwitch r k cur s
      let u := k + retryCallOffset sw
      D r k (field s 688) 32 ≠ 1 ∧
      (D r k (field s 688) 32 ≠ 2 →
        Trail r k (k + 12) stackByte → MissScan r cur K rem (k + 12)) ∧
      (D r k (field s 688) 32 = 2 →
        ∀ ⦃sp⦄, Trail r k u stackByte →
          Here r u (retryRoot cur sw) 0x208280 →
          R r u 7 = proc s → R r u 4 = sp → Room sp 152 →
          Contains (M r u) sp 0x20858a → D r u (field s 688) 32 = 2 →
          ∃ l, Retried r u l (retryRoot cur sw) sp s block ∧
            (Trail r l (l + retryRetOffset sw) stackByte →
              MissScan r cur K rem (l + retryRetOffset sw)))

def MissPlanCont (r : KernelRun) (k : Nat) (cur : Option Slot) (K : Nat → Prop) : Prop :=
  Trail r k (k + 12) stackByte → MissScan r cur K 16 (k + 12)

theorem rootBeforeExact (o : Ordinary r) (hw : Hardware r) (sw : Bool)
    (h : Here r k (rootOf cur) (if sw then 0x208572 else 0x20857e))
    (room : Room sp 80) (c : Parked r k sp j slot) (roots : Roots r k cur)
    (svc : sw = true → slot = 0) :
    Walk r k (k + if sw then 4 else 0) (retryRoot cur sw) 0x20857e (area (down sp 80) 8) ∧
    Parked r (k + if sw then 4 else 0) sp j slot ∧
    R r (k + if sw then 4 else 0) 15 = R r k 15 := by
  cases sw
  · exact ⟨⟨h,.refl⟩,c,rfl⟩
  simp only [↓reduceIte]
  have eq := svc rfl
  subst slot
  have e0 := op208572 o h (a := field 0 728) rfl
    (fieldLoc _ (by decide))
  have e1 := callRoot o hw e0.atEnd (e0.val.trans roots.service) (rootOk (some 0))
    (sp := down sp 80) (by rw [e0.other 4 (by decide),c.rsp]; exact downSub sp 72 8)
    (room.push e0.atEnd.bank 80 (by decide)) 0xffffef6e bytes208579 rfl (by decide)
  refine ⟨⟨e1.atEnd,e0.trail.before e1.trail⟩,⟨?_,?_,?_,?_,?_⟩,?_⟩
  · rw [e1.regs 4,e0.other 4 (by decide),c.rsp]
  · rw [e1.regs 5,e0.other 5 (by decide),c.rbp]
  · rw [e1.regs 12,e0.other 12 (by decide),c.count]
  · rw [e1.regs 13,e0.other 13 (by decide),c.index]
  · rw [e1.regs 14,e0.other 14 (by decide),c.offset]
  · rw [e1.regs 15,e0.other 15 (by decide)]

theorem restoreRootExact (o : Ordinary r) (hw : Hardware r) (sw : Bool)
    (h : Here r k (retryRoot cur sw) 0x20858a)
    (room : Room sp 80) (c : Parked r k sp j slot) (roots : Roots r k cur)
    (flag : (R r k 15).setWidth 8 = flagByte sw) :
    Walk r k (k + if sw then 15 else 2) (rootOf cur) 0x2085c2 (area (down sp 80) 8) ∧
    Parked r (k + if sw then 15 else 2) sp j slot ∧
    R r (k + if sw then 15 else 2) 0 = R r k 0 := by
  cases sw
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have e0 := op20858a o h
    have e1 := op20858d o e0.atEnd true (by rw [e0.zero,flag]; rfl)
    refine ⟨⟨e1.atEnd,(e0.trail.trans e1.trail).widen (fun _ e => False.elim e)⟩,⟨?_,?_,?_,?_,?_⟩,?_⟩
    · rw [e1.regs 4,e0.regs 4,c.rsp]
    · rw [e1.regs 5,e0.regs 5,c.rbp]
    · rw [e1.regs 12,e0.regs 12,c.count]
    · rw [e1.regs 13,e0.regs 13,c.index]
    · rw [e1.regs 14,e0.regs 14,c.offset]
    · rw [e1.regs,e0.regs]
  simp only [↓reduceIte]
  have e0 := op20858a o h
  have e1 := op20858d o e0.atEnd false (by rw [e0.zero,flag]; rfl)
  have e2 := op20858f o e1.atEnd
  have e3 := op208595 o e2.atEnd
  have e4 := op20859c o e3.atEnd
  have e5 := op2085a1 o e4.atEnd
  have e6 := op2085a4 o e5.atEnd
  have e7 := op2085ab o e6.atEnd
  have e8 := op2085b0 o e7.atEnd
  have curVal : R r (k+3) 6 = (key cur).setWidth 64 := by
    rw [e2.val,(e0.trail.trans e1.trail).read _ _ (by decide) (fun _ _ => id),roots.current]
  have pm : R r (k+9) 2 = prevRootAddr cur := by
    rw [e8.val,e7.zero,e6.zero,e5.zero,e4.other 6 (by decide),e3.other 6 (by decide),
      curVal,e4.val,e7.val,e7.other 2 (by decide),e6.val,e5.regs 1,e4.other 1 (by decide),
      e3.val,curVal,selectRoot]
  have e9 := op2085b4 o e8.atEnd (a := prevRootAddr cur) (by rw [pm]; exact BitVec.add_zero _) (prevLoc cur)
  have oldRoot : R r (k+10) 7 = rootOf cur := by
    have bd := prevRange cur
    rw [e9.val,((((((((e0.trail.trans e1.trail).trans e2.trail).trans e3.trail).trans e4.trail).trans e5.trail).trans e6.trail).trans e7.trail).trans e8.trail).read _ _ (by omega) (fun _ _ => id),roots.prev]
  have e10 := op2085b7 o e9.atEnd
  have e11 := callRoot o hw e10.atEnd ((e10.other 7 (by decide)).trans oldRoot) (rootOk cur)
    (sp := down sp 80) (by rw [e10.other 4 (by decide),e9.other 4 (by decide),e8.other 4 (by decide),e7.other 4 (by decide),e6.other 4 (by decide),e5.regs 4,e4.other 4 (by decide),e3.other 4 (by decide),e2.other 4 (by decide),e1.regs 4,e0.regs 4,c.rsp]; exact downSub sp 72 8)
    (room.push e10.atEnd.bank 80 (by decide)) 0xffffef2d bytes2085ba rfl (by decide)
  have e12 := op2085bf o e11.atEnd
  refine ⟨⟨e12.atEnd,((((((((((((e0.trail.trans e1.trail).trans e2.trail).trans e3.trail).trans e4.trail).trans e5.trail).trans e6.trail).trans e7.trail).trans e8.trail).trans e9.trail).trans e10.trail).before e11.trail).after e12.trail)⟩,⟨?_,?_,?_,?_,?_⟩,?_⟩
  · rw [e12.other 4 (by decide),e11.regs 4,e10.other 4 (by decide),e9.other 4 (by decide),e8.other 4 (by decide),e7.other 4 (by decide),e6.other 4 (by decide),e5.regs 4,e4.other 4 (by decide),e3.other 4 (by decide),e2.other 4 (by decide),e1.regs 4,e0.regs 4,c.rsp]
  · rw [e12.other 5 (by decide),e11.regs 5,e10.other 5 (by decide),e9.other 5 (by decide),e8.other 5 (by decide),e7.other 5 (by decide),e6.other 5 (by decide),e5.regs 5,e4.other 5 (by decide),e3.other 5 (by decide),e2.other 5 (by decide),e1.regs 5,e0.regs 5,c.rbp]
  · rw [e12.other 12 (by decide),e11.regs 12,e10.other 12 (by decide),e9.other 12 (by decide),e8.other 12 (by decide),e7.other 12 (by decide),e6.other 12 (by decide),e5.regs 12,e4.other 12 (by decide),e3.other 12 (by decide),e2.other 12 (by decide),e1.regs 12,e0.regs 12,c.count]
  · rw [e12.other 13 (by decide),e11.regs 13,e10.other 13 (by decide),e9.other 13 (by decide),e8.other 13 (by decide),e7.other 13 (by decide),e6.other 13 (by decide),e5.regs 13,e4.other 13 (by decide),e3.other 13 (by decide),e2.other 13 (by decide),e1.regs 13,e0.regs 13,c.index]
  · rw [e12.other 14 (by decide),e11.regs 14,e10.other 14 (by decide),e9.other 14 (by decide),e8.other 14 (by decide),e7.other 14 (by decide),e6.other 14 (by decide),e5.regs 14,e4.other 14 (by decide),e3.other 14 (by decide),e2.other 14 (by decide),e1.regs 14,e0.regs 14,c.offset]
  · rw [e12.val,e11.regs 15,e10.val,e9.other 0 (by decide),e8.other 0 (by decide),e7.other 0 (by decide),e6.other 0 (by decide),e5.regs 0,e4.other 0 (by decide),e3.other 0 (by decide),e2.other 0 (by decide),e1.regs 0,e0.regs 0]

theorem skipLast (o : Ordinary r) (h : Here r k root 0x2085f0)
    (c : Selected r k cur sp 15 slot) (miss : D r k (field slot 688) 32 ≠ 1) :
    Walk r k (k+6) root 0x208606 noWrite ∧ R r (k+6) 4 = down sp 72 := by
  have e0 := op2085f0 o h (a := field slot 688) (by rw [c.state]; exact BitVec.add_zero _)
    (fieldLoc _ (by decide))
  have e1 := op2085f3 o e0.atEnd
  have e2 := op2085f7 o e1.atEnd false (by rw [e1.zero,e0.zero,decide_eq_false miss])
  have e3 := op2085f9 o e2.atEnd
  have count : R r (k+4) 12 = num 16 := by
    rw [e3.val,e2.regs 12,e1.other 12 (by decide),e0.regs 12,c.count]
    decide
  have e4 := op2085fc o e3.atEnd
  have e5 := op208600 o e4.atEnd true (by rw [e4.zero,count]; decide)
  have path := (((((e0.trail.trans e1.trail).trans e2.trail).trans e3.trail).trans e4.trail).trans e5.trail)
  refine ⟨⟨e5.atEnd,path⟩,?_⟩
  rw [e5.regs 4,e4.regs 4,e3.other 4 (by decide),e2.regs 4,e1.other 4 (by decide),e0.regs 4,c.rsp]

def MissState (r : KernelRun) (k : Nat) (cur : Option Slot) (sp : Word) (rem : Nat) : Prop :=
  if rem = 0 then Here r k (rootOf cur) 0x208606 ∧ R r k 4 = down sp 72
  else Here r k (rootOf cur) 0x208530 ∧ Cursor r k cur sp (16 - rem)

theorem scanMissBlocked {Cont : Nat → Prop} (o : Ordinary r) (hw : Hardware r)
    (h : Here r k (rootOf cur) 0x208530)
    (room : Room sp 232) (c : Cursor r k cur sp j) (roots : Roots r k cur) (hj : j < 16)
    (blk : D r k (field (candidate cur j) 688) 32 = 2)
    (cb : ∀ ⦃sp'⦄,
      let s := candidate cur j
      let sw := serviceSwitch r k cur s
      let u := k + retryCallOffset sw
      Trail r k u stackByte →
      Here r u (retryRoot cur sw) 0x208280 →
      R r u 7 = proc s → R r u 4 = sp' → Room sp' 152 →
      Contains (M r u) sp' 0x20858a → D r u (field s 688) 32 = 2 →
      ∃ l, Retried r u l (retryRoot cur sw) sp' s block ∧
        (Trail r l (l + retryRetOffset sw) stackByte → Cont (l + retryRetOffset sw))) :
    let sw := serviceSwitch r k cur (candidate cur j)
    ∃ l, Walk r k (l + retryRetOffset sw) (rootOf cur)
        (if j + 1 < 16 then 0x208530 else 0x208606) (scratch sp) ∧
      k < l + retryRetOffset sw ∧
      MissState r (l + retryRetOffset sw) cur sp (15 - j) ∧
      Cont (l + retryRetOffset sw) := by
  let s := candidate cur j
  let sw := serviceSwitch r k cur s
  have room80 := room.weaken (by decide : 80 ≤ 232)
  have b48 := room.downNat 48 (by decide)
  have b56 := room.downNat 56 (by decide)
  have b64 := room.downNat 64 (by decide)
  have b80 := room.downNat 80 (by decide)
  have bot := room.lo
  have top := room.hi
  obtain ⟨v, cv⟩ := visit o h room80 c hj (slot := s) rfl true (decide_eq_true blk)
  have rv := roots.move v.trail (fun _ bad => False.elim bad)
  have swEq : serviceSwitch r (k + 6) cur s = sw := rfl
  obtain ⟨rf, prf, al, localState⟩ := retryFlag o v.atEnd room80 cv rv
  rw [swEq] at rf al
  have f1 : Trail r (k + 6) (k + 14) (scratch sp) := rf.trail.widen (fun y hit => by
    unfold area at hit; unfold scratch localStack; omega)
  have r1 := rv.move f1 (by unfold scratch localStack; intros; omega)
  obtain ⟨rb, prb, bl⟩ := rootBeforeExact o hw sw rf.atEnd room80 prf r1
    (fun on => (serviceSwitch_iff.mp (swEq ▸ on)).1)
  have f2 : Trail r k (k + 14 + if sw then 4 else 0) (scratch sp) :=
    v.trail.before (f1.trans (rb.trail.widen (fun y hit => by
      unfold area at hit; unfold scratch localStack; omega)))
  have e0 := op20857e o rb.atEnd
  have e1 : Push r (k + 14 + (if sw then 4 else 0) + 1) (retryRoot cur sw) 0x208280 (down sp 80) 0x20858a :=
    pushed e0.atEnd.bank (call o e0.atEnd.dest
      (by rw [show reg _ 4 = _ from e0.other 4 (by decide), prb.rsp]; exact downSub sp 72 8)
      (room.push e0.atEnd.bank 80 (by decide)) 0xfffffcf6 bytes208585 (by decide))
  have uEq : k + 14 + (if sw then 4 else 0) + 2 = k + retryCallOffset sw := by
    cases sw <;> simp [retryCallOffset] <;> omega
  have preCall : Trail r k (k + 14 + (if sw then 4 else 0) + 2) (scratch sp) :=
    f2.trans ((e0.trail.before e1.trail).widen (fun y hit => by
      unfold area at hit; unfold scratch localStack; omega))
  have preStack : Trail r k (k + retryCallOffset sw) stackByte :=
    uEq ▸ preCall.widen (stackBound (room.more 48 (by decide)).hi)
  have di : R r (k + 14 + (if sw then 4 else 0) + 2) 7 = proc s := by
    rw [e1.other 7 (by decide), e0.val, prb.offset, procEq]
  have stAt : D r (k + 14 + (if sw then 4 else 0) + 2) (field s 688) 32 = 2 := by
    rw [scratchRead preCall _ _ (by rw [fieldNat _ (by decide)]; omega), blk]
  have atU : Here r (k + retryCallOffset sw) (retryRoot cur sw) 0x208280 := uEq ▸ e1.atEnd
  have diU : R r (k + retryCallOffset sw) 7 = proc s := uEq ▸ di
  have ptrU : R r (k + retryCallOffset sw) 4 = down sp 80 := uEq ▸ e1.ptr
  have topU : Contains (M r (k + retryCallOffset sw)) (down sp 80) 0x20858a := uEq ▸ e1.top
  have stU : D r (k + retryCallOffset sw) (field s 688) 32 = 2 := uEq ▸ stAt
  obtain ⟨l, ret, hCont⟩ := cb preStack atU diU ptrU (room.more 80 (by decide)) topU stU
  have retScratch : Trail r (k + retryCallOffset sw) l (scratch sp) :=
    ret.trail.widen (fun y hit =>
      match hit with
      | .inl hs => by unfold localStack at hs; unfold scratch localStack; omega
      | .inr ⟨ne, _⟩ => False.elim (ne rfl))
  have save (regIdx : BitVec 5) (ok : callee regIdx) (ne4 : regIdx ≠ 4) (ne7 : regIdx ≠ 7) :
      R r l regIdx = R r (k + 14 + (if sw then 4 else 0)) regIdx := by
    have r1 := ret.saved regIdx ok ne4
    rw [← uEq] at r1
    rw [r1, e1.other regIdx ne4, e0.other regIdx ne7]
  have pl : Parked r l sp j s := ⟨
    by rw [ret.ptr, show down sp 80 = down sp 72 - 8 from (downSub sp 72 8).symm, BitVec.sub_add_cancel],
    by rw [save 5 (by unfold callee; decide) (by decide) (by decide), prb.rbp],
    by rw [save 12 (by unfold callee; decide) (by decide) (by decide), prb.count],
    by rw [save 13 (by unfold callee; decide) (by decide) (by decide), prb.index],
    by rw [save 14 (by unfold callee; decide) (by decide) (by decide), prb.offset]⟩
  have fl : (R r l 15).setWidth 8 = flagByte sw := by
    rw [save 15 (by unfold callee; decide) (by decide) (by decide), bl, al]
  have toL : Trail r k l (scratch sp) := (uEq ▸ preCall).trans retScratch
  have rl := roots.move toL (by unfold scratch localStack; intros; omega)
  obtain ⟨rr, prr, ax⟩ := restoreRootExact o hw sw ret.atEnd room80 pl rl fl
  have rrScratch : Trail r l (l + if sw then 15 else 2) (scratch sp) :=
    rr.trail.widen (fun y hit => by unfold area at hit; unfold scratch localStack; omega)
  have toRR : Trail r k (l + if sw then 15 else 2) (scratch sp) := toL.trans rrScratch
  have afterFlag : Trail r (k + 14) (l + if sw then 15 else 2)
      (fun y => area (down sp 80) 8 y ∨ syscallWrites (down sp 80) s block y) := by
    have a1 : Trail r (k + 14) (k + 14 + (if sw then 4 else 0) + 2) (area (down sp 80) 8) :=
      rb.trail.trans (e0.trail.before e1.trail)
    have a2 : Trail r (k + 14) l (fun y => area (down sp 80) 8 y ∨ syscallWrites (down sp 80) s block y) :=
      (uEq ▸ a1).join ret.trail
    exact a2.trans (rr.trail.widen fun _ => Or.inl)
  have savedLocal1 : D r (l + if sw then 15 else 2) (down sp 56) 64 = beginAt cur := by
    have a0 := v.trail.before (rf.trail.join afterFlag)
    rw [a0.read _ _ (by omega) (by
      unfold area syscallWrites localStack
      intro y hit bad
      rcases bad with h1 | (h2 | (h3 | ⟨ne, _⟩))
      · omega
      · omega
      · omega
      · exact ne rfl), c.localStart]
  have savedLocal2 : D r (l + if sw then 15 else 2) (down sp 64) 64 = field s 688 := by
    rw [afterFlag.read _ _ (by omega) (by
      unfold area syscallWrites localStack
      intro y hit bad
      rcases bad with h2 | (h3 | ⟨ne, _⟩)
      · omega
      · omega
      · exact ne rfl), localState]
  have stillBlk : D r (l + if sw then 15 else 2) (field s 688) 32 = 2 := by
    rw [scratchRead toRR _ _ (by rw [fieldNat _ (by decide)]; omega), blk]
  obtain ⟨rc, prc, _⟩ := retryCompare o rr.atEnd room80 prr (ax.trans ret.result)
    savedLocal1 savedLocal2 stillBlk
  rw [ite_eq_left rfl] at rc
  have postBlk : D r ((l + if sw then 15 else 2) + 7) (field s 688) 32 = 2 := by
    rw [rc.trail.read _ _ (by rw [fieldNat _ (by decide)]; omega) (fun _ _ => id), stillBlk]
  have endEq : (l + if sw then 15 else 2) + 7 + 6 = l + retryRetOffset sw := by
    cases sw <;> simp [retryRetOffset] <;> omega
  have ltStep : k < l + retryRetOffset sw := by
    have h1 := preCall.order
    have h2 := ret.trail.order
    cases sw <;> simp [retryCallOffset, retryRetOffset] at uEq h2 ⊢ <;> omega
  by_cases hlt : j + 1 < 16
  · obtain ⟨st, cst⟩ := skipTail o rc.atEnd room80 prc hlt (by rw [postBlk]; decide)
    have postTrail : Trail r l (l + retryRetOffset sw) (scratch sp) :=
      endEq ▸ ((rrScratch.after rc.trail).after st.trail)
    have postStack : Trail r l (l + retryRetOffset sw) stackByte :=
      postTrail.widen (stackBound (room.more 48 (by decide)).hi)
    have idxEq : 16 - (15 - j) = j + 1 := by omega
    refine ⟨l, ⟨?_, toL.trans postTrail⟩, ltStep, ?_, hCont postStack⟩
    · rw [ite_eq_left hlt]; exact endEq ▸ st.atEnd
    · unfold MissState; rw [ite_eq_right (by omega : ¬ (15 - j = 0)), idxEq]
      exact ⟨endEq ▸ st.atEnd, endEq ▸ cst⟩
  · have hj15 : j = 15 := by omega
    subst j
    obtain ⟨sl, rsl⟩ := skipLast o rc.atEnd prc (by rw [postBlk]; decide)
    have postTrail : Trail r l (l + retryRetOffset sw) (scratch sp) :=
      endEq ▸ ((rrScratch.after rc.trail).after sl.trail)
    have postStack : Trail r l (l + retryRetOffset sw) stackByte :=
      postTrail.widen (stackBound (room.more 48 (by decide)).hi)
    refine ⟨l, ⟨?_, toL.trans postTrail⟩, ltStep, ?_, hCont postStack⟩
    · rw [ite_eq_right hlt]; exact endEq ▸ sl.atEnd
    · unfold MissState; rw [ite_eq_left (by decide : 15 - 15 = 0)]
      exact ⟨endEq ▸ sl.atEnd, endEq ▸ rsl⟩

theorem pickMissLoop {K : Nat → Prop} (o : Ordinary r) (hw : Hardware r)
    (room : Room sp 232) (roots : Roots r k cur)
    (rem : Nat) (hrem : rem ≤ 16) (st : MissState r k cur sp rem)
    (plan : MissScan r cur K rem k) :
    ∃ m, Walk r k m (rootOf cur) 0x208606 (scratch sp) ∧
      (0 < rem → k < m) ∧ R r m 4 = down sp 72 ∧ K m := by
  induction rem generalizing k with
  | zero =>
    unfold MissState at st
    rw [ite_eq_left rfl] at st
    exact ⟨k, ⟨st.1, .refl⟩, fun h => absurd h (by omega), st.2, plan⟩
  | succ rem ih =>
    have hj : 15 - rem < 16 := by omega
    have idxEq : 16 - (rem + 1) = 15 - rem := by omega
    have room80 := room.weaken (by decide : 80 ≤ 232)
    unfold MissState at st
    rw [ite_eq_right (Nat.succ_ne_zero rem), idxEq] at st
    obtain ⟨hk, ck⟩ := st
    obtain ⟨ne1, onSkip, onBlk⟩ := plan
    let j := 15 - rem
    let s := candidate cur j
    by_cases blk : D r k (field s 688) 32 = 2
    · obtain ⟨l, wStep, ltStep, stNext, restNext⟩ :=
        scanMissBlocked o hw hk room ck roots hj blk (onBlk blk)
      have remEq : 15 - (15 - rem) = rem := by omega
      rw [remEq] at stNext
      have rootsNext := roots.move wStep.trail (by unfold scratch localStack; intros; omega)
      obtain ⟨m, wm, _, rspM, hKm⟩ := ih rootsNext (by omega) stNext restNext
      exact ⟨m, ⟨wm.atEnd, wStep.trail.trans wm.trail⟩,
        fun _ => Nat.lt_of_lt_of_le ltStep wm.trail.order, rspM, hKm⟩
    · obtain ⟨v, cv⟩ := visit o hk room80 ck hj (slot := s) rfl false (decide_eq_false blk)
      have ne1' : D r (k + 6) (field s 688) 32 ≠ 1 := by
        rw [v.trail.read _ _ (by rw [fieldNat _ (by decide)]; omega) (fun _ _ => id)]
        exact ne1
      by_cases hlt : j + 1 < 16
      · obtain ⟨sk, csk⟩ := skipTail o v.atEnd room80 cv hlt ne1'
        have stepTr : Trail r k (k + 12) (scratch sp) :=
          (v.trail.trans sk.trail).widen (fun _ bad => False.elim bad)
        have stepStack : Trail r k (k + 12) stackByte :=
          stepTr.widen (stackBound (room.more 48 (by decide)).hi)
        have remNe : rem ≠ 0 := by omega
        have idxNext : 16 - rem = j + 1 := by omega
        have stNext : MissState r (k + 12) cur sp rem := by
          unfold MissState; rw [ite_eq_right remNe, idxNext]; exact ⟨sk.atEnd, csk⟩
        have rootsNext := roots.move stepTr (by unfold scratch localStack; intros; omega)
        obtain ⟨m, wm, _, rspM, hKm⟩ := ih rootsNext (by omega) stNext (onSkip blk stepStack)
        exact ⟨m, ⟨wm.atEnd, stepTr.trans wm.trail⟩, fun _ => by have := wm.trail.order; omega, rspM, hKm⟩
      · have hj15 : j = 15 := by omega
        have hrem0 : rem = 0 := by omega
        subst hrem0
        obtain ⟨sl, rsl⟩ := skipLast o v.atEnd (hj15 ▸ cv) ne1'
        have stepTr : Trail r k (k + 12) (scratch sp) :=
          (v.trail.trans sl.trail).widen (fun _ bad => False.elim bad)
        have stepStack : Trail r k (k + 12) stackByte :=
          stepTr.widen (stackBound (room.more 48 (by decide)).hi)
        have stNext : MissState r (k + 12) cur sp 0 := by
          unfold MissState; rw [ite_eq_left rfl]; exact ⟨sl.atEnd, rsl⟩
        have rootsNext := roots.move stepTr (by unfold scratch localStack; intros; omega)
        obtain ⟨m, wm, _, rspM, hKm⟩ := ih rootsNext (by omega) stNext (onSkip blk stepStack)
        exact ⟨m, ⟨wm.atEnd, stepTr.trans wm.trail⟩, fun _ => by have := wm.trail.order; omega, rspM, hKm⟩

theorem pickMissFinish (o : Ordinary r) (h : Here r k root 0x208606)
    (_room : Room sp 80) (rsp : R r k 4 = down sp 72) (entry : Nat)
    (words : Words (M r k) (down sp 48) (pickWords r entry ret)) (low : ret.toNat < 2^32) :
    Walk r k (k+10) root ret (area (down sp 80) 8) ∧ R r (k+10) 4 = sp + 8 ∧
      R r (k+10) 0 = 0xffffffff ∧ (∀ j, callee j → j ≠ 4 → R r (k+10) j = R r entry j) := by
  have e0 := op208606 o h
  have e2 := op20860b o e0.atEnd
  have e3 := op20860d o e2.atEnd
  have path := (e0.trail.trans e2.trail).trans e3.trail
  have ptr : R r (k+3) 4 = down sp 48 := by
    rw [e3.val,e2.other 4 (by decide),e0.other 4 (by decide),rsp]
    simp only [down,BitVec.sub_eq_add_neg,BitVec.add_assoc]
    exact congrArg (sp + ·) (by decide)
  have ax3 : R r (k+3) 0 = 0xffffffff := by
    rw [e3.other 0 (by decide),e2.val,e0.val]
    decide
  obtain ⟨a,pos,ax,regs⟩ := pickPop o e3.atEnd ptr entry (words.above (.plain path.below)) low
  exact ⟨⟨a.atEnd,(path.trans a.trail).widen (fun _ bad => False.elim bad)⟩,pos,ax.trans ax3,regs⟩

structure Missed (r : KernelRun) (k l : Nat) (root sp ret : Word) : Prop
    extends Walk r k l root ret (localStack sp) where
  strict : k < l
  ptr : R r l 4 = sp + 8
  resultNone : R r l 0 = 0xffffffff
  saved : ∀ j, callee j → j ≠ 4 → R r l j = R r k j

theorem Missed.above (h : Missed r k l root sp ret) : Above (M r l) (M r k) sp := by
  intro x lo hi
  exact h.trail.byte x (.inl hi) (by unfold localStack; omega)

theorem Missed.preserves (h : Missed r k l root sp ret) (room : Room sp 80) (nxt : Slot) :
    Preserved r k l nxt none :=
  preserve (h.trail.widen (fun y hit => .inl (.inl (stackBound room.hi y hit))))

theorem pickNextMissCont {K : Nat → Prop}
    (o : Ordinary r) (hw : Hardware r) (h : Here r k (rootOf cur) 0x208510)
    (ptr : R r k 4 = sp) (room : Room sp 232) (top : Contains (M r k) sp ret)
    (low : ret.toNat < 2^32) (roots : Roots r k cur) (plan : MissPlanCont r k cur K) :
    ∃ m, Missed r k (m + 10) (rootOf cur) sp ret ∧
      Trail r m (m + 10) (localStack sp) ∧ K m := by
  have room80 := room.weaken (by decide : 80 ≤ 232)
  obtain ⟨a, ca, words⟩ := pickStart o h ptr room80 top roots
  have aStack : Trail r k (k + 12) stackByte := a.trail.widen (stackBound room.hi)
  have roots12 := roots.move a.trail (by intro y hit; have := hit.1; omega)
  have st0 : MissState r (k + 12) cur sp 16 := by
    unfold MissState; rw [ite_eq_right (by decide : ¬ (16 = 0))]; exact ⟨a.atEnd, ca⟩
  obtain ⟨m, b, ltM, rspM, hKm⟩ := pickMissLoop o hw room roots12 16 (by decide) st0 (plan aStack)
  have wordsM : Words (M r m) (down sp 48) (pickWords r k ret) := by
    apply words.above
    intro x lo hi
    exact b.trail.byte x (.inl hi) (by unfold scratch localStack; omega)
  obtain ⟨d, pos, ax, regs⟩ := pickMissFinish o b.atEnd room80 rspM k wordsM low
  have dLocal : Trail r m (m + 10) (localStack sp) := d.trail.widen (fun y hit => by
    have := room.lo
    unfold area at hit
    unfold localStack
    rw [room.downNat 80 (by decide)] at hit
    omega)
  have bLocal : Trail r (k + 12) m (localStack sp) := b.trail.widen (fun y hit => by
    have := room.lo
    unfold scratch localStack at hit
    unfold localStack
    rw [room.downNat 48 (by decide)] at hit
    omega)
  refine ⟨m, ⟨⟨d.atEnd, (a.trail.trans bLocal).trans dLocal⟩, ?_, pos, ax, regs⟩, dLocal, hKm⟩
  have := ltM (by decide)
  omega

end Sched
open Sched

namespace Sched

def rrPos (cur : Option Slot) (nxt : Slot) : Nat :=
  (16 + nxt.val - cur.elim 0 (fun s => (s.val + 1) % 16)) % 16

theorem rrPos_lt (cur : Option Slot) (nxt : Slot) : rrPos cur nxt < 16 :=
  Nat.mod_lt _ (by decide)

theorem rrPos_hit (cur : Option Slot) (nxt : Slot) : candidate cur (rrPos cur nxt) = nxt := by
  cases cur with
  | none => revert nxt; decide +kernel
  | some s => revert s nxt; decide +kernel

theorem rrPos_unique (cur : Option Slot) (nxt : Slot) (j : Nat) (hj : j < 16)
    (ne : j ≠ rrPos cur nxt) : candidate cur j ≠ nxt := by
  have all : ∀ (c : Option Slot) (n : Slot) (i : Slot),
      i.val ≠ rrPos c n → candidate c i.val ≠ n := by
    intro c; cases c with
    | none => decide +kernel
    | some s => revert s; decide +kernel
  exact all cur nxt ⟨j, hj⟩ ne

theorem MissScan.ofRange {k0 : Nat} {cur : Option Slot}
    (rem : Nat) (hrem : rem ≤ 16)
    (missAbove : ∀ j, 16 - rem ≤ j → j < 16 → Miss r k0 cur (candidate cur j))
    {k : Nat} (tr : Trail r k0 k stackByte) :
    MissScan r cur (fun _ => True) rem k := by
  induction rem generalizing k with
  | zero => exact True.intro
  | succ rem ih =>
    let j := 15 - rem
    have hj : j < 16 := by omega
    let s := candidate cur j
    have stEq : D r k (field s 688) 32 = D r k0 (field s 688) 32 :=
      tr.read _ _ (by rw [fieldNat _ (by decide)]; omega) (by
        unfold area stackByte; rw [fieldNat _ (by decide)]; intros; omega)
    have mj := missAbove j (by omega) hj
    refine ⟨by rw [stEq]; exact mj.1,
      fun _ tStep => ih (by omega) (fun i hlo hhi => missAbove i (by omega) hhi) (tr.trans tStep), ?_⟩
    intro blk sp tPre hAt di ptr room top stAt
    have cb := (mj.2 (stEq.symm.trans blk)).move tr
    obtain ⟨l, ret, _⟩ := cb tPre hAt di ptr room top stAt
    refine ⟨l, ret, fun tPost => ?_⟩
    have retStack : Trail r (k + retryCallOffset (serviceSwitch r k cur s)) l stackByte :=
      ret.trail.widen (fun y hit =>
        match hit with
        | .inl hs => stackBound room.hi y hs
        | .inr ⟨ne, _⟩ => False.elim (ne rfl))
    exact ih (by omega) (fun i hlo hhi => missAbove i (by omega) hhi)
      (((tr.trans tPre).trans retStack).trans tPost)

theorem scanWinBlockedAt {cur : Option Slot} {j : Nat} {slot : Slot} {rv : Word}
    {Post : Nat → Nat → Prop} (o : Ordinary r) (hw : Hardware r)
    (h : Here r k (rootOf cur) 0x208530)
    (room : Room sp 232) (c : Cursor r k cur sp j) (roots : Roots r k cur) (hj : j < 16)
    (pick : candidate cur j = slot) (blk : D r k (field slot 688) 32 = 2) (ne : rv ≠ block)
    (cb : Trail r k (k + retryCallOffset (serviceSwitch r k cur slot)) stackByte →
      CallbackAt r (k + retryCallOffset (serviceSwitch r k cur slot))
        (retryRoot cur (serviceSwitch r k cur slot)) slot rv Post) :
    ∃ l, Walk r k l (rootOf cur) 0x20860b (scanned sp slot (some rv)) ∧
      Won r l sp slot (some rv) ∧ AfterRetry r k l Post := by
  let sw := serviceSwitch r k cur slot
  have room80 := room.weaken (by decide : 80 ≤ 232)
  have b48 := room.downNat 48 (by decide)
  have b56 := room.downNat 56 (by decide)
  have b64 := room.downNat 64 (by decide)
  have b80 := room.downNat 80 (by decide)
  have bot := room.lo
  have top := room.hi
  obtain ⟨v, cv⟩ := visit o h room80 c hj pick true (decide_eq_true blk)
  have rvRoots := roots.move v.trail (fun _ bad => False.elim bad)
  have swEq : serviceSwitch r (k + 6) cur slot = sw := rfl
  obtain ⟨rf, prf, al, localState⟩ := retryFlag o v.atEnd room80 cv rvRoots
  rw [swEq] at rf al
  have f1 : Trail r (k + 6) (k + 14) (scratch sp) := rf.trail.widen (fun y hit => by
    unfold area at hit; unfold scratch localStack; omega)
  have r1 := rvRoots.move f1 (by unfold scratch localStack; intros; omega)
  obtain ⟨rb, prb, bl⟩ := rootBeforeExact o hw sw rf.atEnd room80 prf r1
    (fun on => (serviceSwitch_iff.mp (swEq ▸ on)).1)
  have f2 : Trail r k (k + 14 + if sw then 4 else 0) (scratch sp) :=
    v.trail.before (f1.trans (rb.trail.widen (fun y hit => by
      unfold area at hit; unfold scratch localStack; omega)))
  have e0 := op20857e o rb.atEnd
  have e1 : Push r (k + 14 + (if sw then 4 else 0) + 1) (retryRoot cur sw) 0x208280 (down sp 80) 0x20858a :=
    pushed e0.atEnd.bank (call o e0.atEnd.dest
      (by rw [show reg _ 4 = _ from e0.other 4 (by decide), prb.rsp]; exact downSub sp 72 8)
      (room.push e0.atEnd.bank 80 (by decide)) 0xfffffcf6 bytes208585 (by decide))
  have uEq : k + 14 + (if sw then 4 else 0) + 2 = k + retryCallOffset sw := by
    cases sw <;> simp [retryCallOffset] <;> omega
  have preCall : Trail r k (k + 14 + (if sw then 4 else 0) + 2) (scratch sp) :=
    f2.trans ((e0.trail.before e1.trail).widen (fun y hit => by
      unfold area at hit; unfold scratch localStack; omega))
  have preStack : Trail r k (k + retryCallOffset sw) stackByte :=
    uEq ▸ preCall.widen (stackBound (room.more 48 (by decide)).hi)
  have di : R r (k + 14 + (if sw then 4 else 0) + 2) 7 = proc slot := by
    rw [e1.other 7 (by decide), e0.val, prb.offset, procEq]
  have stAt : D r (k + 14 + (if sw then 4 else 0) + 2) (field slot 688) 32 = 2 := by
    rw [scratchRead preCall _ _ (by rw [fieldNat _ (by decide)]; omega), blk]
  obtain ⟨l, ret, hpost⟩ := cb preStack (uEq ▸ e1.atEnd) (uEq ▸ di) (uEq ▸ e1.ptr)
    (room.more 80 (by decide)) (uEq ▸ e1.top) (uEq ▸ stAt)
  have retWork : Trail r (k + retryCallOffset sw) l (work sp slot rv) :=
    ret.trail.widen (fun y hit =>
      match hit with
      | .inl hs => .inl (by unfold localStack at hs; unfold scratch localStack; omega)
      | .inr hr => .inr hr)
  have toL : Trail r k l (work sp slot rv) :=
    ((uEq ▸ preCall).widen (fun _ => Or.inl)).trans retWork
  have save (regIdx : BitVec 5) (ok : callee regIdx) (ne4 : regIdx ≠ 4) (ne7 : regIdx ≠ 7) :
      R r l regIdx = R r (k + 14 + (if sw then 4 else 0)) regIdx := by
    have r1 := ret.saved regIdx ok ne4
    rw [← uEq] at r1
    rw [r1, e1.other regIdx ne4, e0.other regIdx ne7]
  have pl : Parked r l sp j slot := ⟨
    by rw [ret.ptr, show down sp 80 = down sp 72 - 8 from (downSub sp 72 8).symm, BitVec.sub_add_cancel],
    by rw [save 5 (by unfold callee; decide) (by decide) (by decide), prb.rbp],
    by rw [save 12 (by unfold callee; decide) (by decide) (by decide), prb.count],
    by rw [save 13 (by unfold callee; decide) (by decide) (by decide), prb.index],
    by rw [save 14 (by unfold callee; decide) (by decide) (by decide), prb.offset]⟩
  have fl : (R r l 15).setWidth 8 = flagByte sw := by
    rw [save 15 (by unfold callee; decide) (by decide) (by decide), bl, al]
  have rl := roots.move toL (fun _ hit => workSafe hit)
  obtain ⟨rr, prr, ax⟩ := restoreRootExact o hw sw ret.atEnd room80 pl rl fl
  have rrWork : Trail r l (l + if sw then 15 else 2) (work sp slot rv) :=
    rr.trail.widen (fun y hit => .inl (by unfold area at hit; unfold scratch localStack; omega))
  have toRR : Trail r k (l + if sw then 15 else 2) (work sp slot rv) := toL.trans rrWork
  have afterFlag : Trail r (k + 14) (l + if sw then 15 else 2)
      (fun y => area (down sp 80) 8 y ∨ syscallWrites (down sp 80) slot rv y) := by
    have a1 : Trail r (k + 14) (k + 14 + (if sw then 4 else 0) + 2) (area (down sp 80) 8) :=
      rb.trail.trans (e0.trail.before e1.trail)
    have a2 : Trail r (k + 14) l (fun y => area (down sp 80) 8 y ∨ syscallWrites (down sp 80) slot rv y) :=
      (uEq ▸ a1).join ret.trail
    exact a2.trans (rr.trail.widen fun _ => Or.inl)
  have below (y : Nat) (hy : transferByte slot y) : y < 0x1200000 ∨ 2^32 ≤ y := by
    have := transferHigh hy; omega
  have savedLocal1 : D r (l + if sw then 15 else 2) (down sp 56) 64 = beginAt cur := by
    have a0 := v.trail.before (rf.trail.join afterFlag)
    rw [a0.read _ _ (by omega) (by
      unfold area syscallWrites localStack
      intro y hit bad
      by_cases tr : transferByte slot y
      · have := below y tr; omega
      simp only [tr, and_false, or_false] at bad; omega), c.localStart]
  have savedLocal2 : D r (l + if sw then 15 else 2) (down sp 64) 64 = field slot 688 := by
    rw [afterFlag.read _ _ (by omega) (by
      unfold area syscallWrites localStack
      intro y hit bad
      by_cases tr : transferByte slot y
      · have := below y tr; omega
      simp only [tr, and_false, or_false] at bad; omega), localState]
  have stillBlk : D r (l + if sw then 15 else 2) (field slot 688) 32 = 2 := by
    rw [workRead toRR _ _ (fieldBound slot (by decide)), blk]
  obtain ⟨rc, prc, res⟩ := retryCompare o rr.atEnd room80 prr (ax.trans ret.result)
    savedLocal1 savedLocal2 stillBlk
  rw [ite_eq_right ne] at rc
  obtain ⟨cm, pcm, st1, retVal⟩ := commitResult o rc.atEnd room80 prc res
  have tested : Tested r ((l + if sw then 15 else 2) + 7 + 2) slot (some rv) :=
    ⟨st1, fun w hw => by cases hw; exact retVal⟩
  obtain ⟨wt, won⟩ := winTail o cm.atEnd pcm tested
  have fullTrail : Trail r k (((l + if sw then 15 else 2) + 7 + 2) + 3) (scanned sp slot (some rv)) :=
    (((toRR.after rc.trail).join cm.trail).after wt.trail).widen (fun y hit => by
      rcases hit with (hs | ⟨_, ht⟩) | hc
      · exact .inl hs
      · exact .inr ⟨rfl, .inr ht⟩
      · exact .inr ⟨rfl, .inl hc⟩)
  have postPriv : Trail r l (((l + if sw then 15 else 2) + 7 + 2) + 3) privateData := by
    have t1 : Trail r l (l + if sw then 15 else 2) privateData :=
      rr.trail.widen (fun y hit => .inl (by unfold area at hit; omega))
    have t2 : Trail r ((l + if sw then 15 else 2) + 7) ((l + if sw then 15 else 2) + 7 + 2) privateData :=
      cm.trail.widen (fun y hc => by
        refine .inr (.inr ⟨slot, ?_⟩)
        unfold commitBytes area at hc
        rw [fieldNat _ (by decide), fieldNat _ (by decide)] at hc
        unfold area; rw [procNat]; omega)
    exact ((t1.after rc.trail).trans t2).after wt.trail
  refine ⟨((l + if sw then 15 else 2) + 7 + 2) + 3, ⟨wt.atEnd, fullTrail⟩, won,
    ⟨k + retryCallOffset sw, l, preStack.order, ret.trail.order, postPriv.order,
      preStack, hpost, postPriv⟩⟩

end Sched
open Sched

theorem pickNextWakeOrMiss {cur : Option Sched.Slot} {nxt : Sched.Slot} {rv : Word}
    {Post : Nat → Nat → Prop} {wakeAt : Nat}
    (o : Ordinary r) (hw : Hardware r) (h : Here r k (rootOf cur) 0x208510)
    (ptr : R r k 4 = sp) (room : Room sp 232) (top : Contains (M r k) sp ret)
    (low : ret.toNat < 2^32) (roots : Roots r k cur)
    (others : ∀ s : Sched.Slot, s ≠ nxt → Miss r k cur s)
    (blk : D r k (field nxt 688) 32 = 2) (ne : rv ≠ Sched.block)
    (beforeWake : ∀ u, Trail r k u stackByte → u < wakeAt →
      CallbackAt r u (retryRoot cur (serviceSwitch r k cur nxt)) nxt Sched.block)
    (afterWake : ∀ u, Trail r k u stackByte → wakeAt ≤ u →
      CallbackAt r u (retryRoot cur (serviceSwitch r k cur nxt)) nxt rv Post) :
    ∃ l, (Missed r k l (rootOf cur) sp ret ∧ k < wakeAt) ∨
      Picked r k l (rootOf cur) sp ret nxt (some rv) Post := by
  have room80 := room.weaken (by decide : 80 ≤ 232)
  have bot := room.lo
  obtain ⟨a, ca, words⟩ := pickStart o h ptr room80 top roots
  have aStack : Trail r k (k + 12) stackByte := a.trail.widen (stackBound room.hi)
  have roots12 := roots.move a.trail (by intro y hit; have := hit.1; omega)
  have bound : ∀ y, Sched.scratch sp y → stackByte y := stackBound (room.more 48 (by decide)).hi
  let pos := rrPos cur nxt
  have hpos : pos < 16 := rrPos_lt cur nxt
  have scanPre (i : Nat) (hi : i ≤ pos) :
      ∃ t, Walk r (k + 12) t (rootOf cur) 0x208530 (Sched.scratch sp) ∧ Cursor r t cur sp i := by
    induction i with
    | zero => exact ⟨k + 12, ⟨a.atEnd, .refl⟩, ca⟩
    | succ i ih =>
      obtain ⟨t, w, cw⟩ := ih (by omega)
      have tStack : Trail r k t stackByte := aStack.trans (w.trail.widen bound)
      have neNxt : candidate cur i ≠ nxt := rrPos_unique cur nxt i (by omega) (by omega)
      have m0 := others (candidate cur i) neNxt
      have eqSt : D r t (field (candidate cur i) 688) 32 = D r k (field (candidate cur i) 688) 32 :=
        tStack.read _ _ (by rw [fieldNat _ (by decide)]; omega)
          (by unfold area stackByte; rw [fieldNat _ (by decide)]; intros; omega)
      have mT : Miss r t cur (candidate cur i) :=
        ⟨by rw [eqSt]; exact m0.1, fun hb => (m0.2 (eqSt.symm.trans hb)).move tStack⟩
      obtain ⟨l, step, cl⟩ := scanMiss o hw w.atEnd room cw
        (roots12.move w.trail (by intro y hit; have := hit.1; omega)) (by omega) mT
      exact ⟨l, ⟨step.atEnd, w.trail.trans step.trail⟩, cl⟩
  obtain ⟨t, wt, ct⟩ := scanPre pos (Nat.le_refl _)
  have toT : Trail r k t stackByte := aStack.trans (wt.trail.widen bound)
  have rootsT := roots12.move wt.trail (by intro y hit; have := hit.1; omega)
  have swEq : serviceSwitch r t cur nxt = serviceSwitch r k cur nxt := rfl
  have blkT : D r t (field nxt 688) 32 = 2 := by
    rw [toT.read _ _ (by rw [fieldNat _ (by decide)]; omega)
      (by unfold area stackByte; rw [fieldNat _ (by decide)]; intros; omega), blk]
  let u := t + retryCallOffset (serviceSwitch r t cur nxt)
  by_cases hlt : u < wakeAt
  · have hMissNxt : ∀ ⦃sp'⦄,
        let s := candidate cur pos
        let sw := serviceSwitch r t cur s
        let u' := t + retryCallOffset sw
        Trail r t u' stackByte →
        Here r u' (retryRoot cur sw) 0x208280 →
        R r u' 7 = proc s → R r u' 4 = sp' → Room sp' 152 →
        Contains (M r u') sp' 0x20858a → D r u' (field s 688) 32 = 2 →
        ∃ l, Retried r u' l (retryRoot cur sw) sp' s Sched.block ∧
          (Trail r l (l + retryRetOffset sw) stackByte →
            MissScan r cur (fun _ => True) (15 - pos) (l + retryRetOffset sw)) := by
      intro sp'
      dsimp only
      rw [rrPos_hit cur nxt]
      intro tPre hAt di ptrU roomU topU stU
      have trU : Trail r k u stackByte := toT.trans tPre
      have cbAt := beforeWake u trU hlt
      rw [← swEq] at cbAt
      obtain ⟨l, ret, _⟩ := cbAt hAt di ptrU roomU topU stU
      refine ⟨l, ret, fun tPost => ?_⟩
      have retStack : Trail r u l stackByte :=
        ret.trail.widen (fun y hit =>
          match hit with
          | .inl hs => stackBound roomU.hi y hs
          | .inr ⟨hne, _⟩ => False.elim (hne rfl))
      exact MissScan.ofRange (15 - pos) (by omega)
        (fun i hlo hhi => others (candidate cur i) (rrPos_unique cur nxt i hhi (by omega)))
        ((trU.trans retStack).trans tPost)
    obtain ⟨l0, wBlk, ltBlk, stNext, scanRest⟩ :=
      scanMissBlocked o hw wt.atEnd room ct rootsT hpos (by rw [rrPos_hit]; exact blkT) hMissNxt
    have rootsNext := rootsT.move wBlk.trail (by intro y hit; have := hit.1; omega)
    obtain ⟨m, wRest, _, rspM, _⟩ := pickMissLoop o hw room rootsNext (15 - pos) (by omega) stNext scanRest
    have loopScratch : Trail r (k + 12) m (Sched.scratch sp) := (wt.trail.trans wBlk.trail).trans wRest.trail
    have wordsM : Words (M r m) (down sp 48) (pickWords r k ret) := by
      apply words.above
      intro x lo hi
      exact loopScratch.byte x (.inl hi) (by unfold Sched.scratch localStack; omega)
    obtain ⟨d, posD, axD, regsD⟩ := pickMissFinish o wRest.atEnd room80 rspM k wordsM low
    have loopLocal : Trail r (k + 12) m (localStack sp) := loopScratch.widen (fun y hit => by
      unfold Sched.scratch localStack at hit; unfold localStack; rw [room.downNat 48 (by decide)] at hit; omega)
    have dLocal : Trail r m (m + 10) (localStack sp) := d.trail.widen (fun y hit => by
      unfold area at hit; unfold localStack; rw [room.downNat 80 (by decide)] at hit; omega)
    have hkLt : k < wakeAt := by
      have h1 := toT.order
      unfold u at hlt
      omega
    have strictM : k < m + 10 := by
      have h1 := wt.trail.order
      have h2 := wRest.trail.order
      omega
    exact ⟨m + 10, .inl ⟨⟨⟨d.atEnd, (a.trail.trans loopLocal).trans dLocal⟩,
      strictM, posD, axD, regsD⟩, hkLt⟩⟩
  · have hge : wakeAt ≤ u := by omega
    obtain ⟨l, wWin, won, hpost⟩ :=
      scanWinBlockedAt o hw wt.atEnd room ct rootsT hpos (rrPos_hit cur nxt) blkT ne
        (fun tPre => swEq.symm ▸ afterWake u (toT.trans tPre) hge)
    have loopTrail : Trail r (k + 12) l (scanned sp nxt (some rv)) :=
      (wt.trail.widen (fun _ => Or.inl)).trans wWin.trail
    have savedWords : Words (M r l) (down sp 48) (pickWords r k ret) := by
      apply words.above
      intro x lo hi
      apply loopTrail.byte x (.inl hi)
      rintro (⟨_, lt⟩ | ⟨_, hit⟩)
      · omega
      · have := highOrLow hit
        rw [room.downNat 48 (by decide)] at lo
        omega
    obtain ⟨d, posD, axD, regsD⟩ := pickFinish o wWin.atEnd won k savedWords low
    have fullTrail : Trail r k (l + 9) (pickWrites sp nxt (some rv)) :=
      ((a.trail.join loopTrail).after d.trail).widen (fun y hit => by
        rcases hit with hs | (⟨lo, hi⟩ | hr)
        · exact .inl hs
        · rw [room.downNat 48 (by decide)] at hi
          exact .inl ⟨lo, by omega⟩
        · exact .inr hr)
    refine ⟨l + 9, .inr ⟨⟨d.atEnd, fullTrail⟩,
      won.toTested.move d.trail (fun _ bad => False.elim bad), posD, axD, regsD,
      fun _ => (hpost.before toT).after (d.trail.widen (fun _ bad => False.elim bad))⟩⟩

end JobChannel.HTTPS.Agent.Low
