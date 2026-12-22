import Harness.Proofs.PickNextMiss

noncomputable section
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
variable {cur old : Option Slot} {j stop rounds : Nat} {nxt : Slot} {rv : Word}
variable {ans : Option Word}

theorem idlePollOncePrep (o : Ordinary r) (h : Here r k root 0x201e60)
    (ptr : R r k 4 = sp) (room : Room sp 8) (top : Contains (M r k) sp ret) :
    Walk r k (k + 4) root 0x208510 (area (down sp 8) 8) ∧
    (∀ j, R r (k + 4) j = R r k j) ∧ Contains (M r (k + 4)) sp ret := by
  have e0 := op201e60 o h (a := down sp 8) (by rw [ptr]; rfl) (room.push h.bank 8 (by decide))
  have e1 := op201e61 o e0.atEnd
  have ptr1 : R r (k + 2) 4 = down sp 8 := (e1.other 4 (by decide)).trans e0.ptr
  have top1 : Contains (M r (k + 2)) (down sp 8) (R r k 5) := e0.top.move e1.trail.below
  have e2 := op201e64 o e1.atEnd ptr1 top1
  have w2 := sameWalk e1.atEnd.bank e2.toNext
  have e3 := op201e65 o w2.atEnd
  have path : Trail r k (k + 4) (area (down sp 8) 8) :=
    e0.trail.after ((e1.trail.trans w2.trail).trans e3.trail)
  refine ⟨⟨e3.atEnd, path⟩, ?_, ?_⟩
  · intro regIdx
    by_cases h4 : regIdx = 4
    · subst regIdx
      rw [e3.regs 4, show R r (k + 3) 4 = down sp 8 + 8 from e2.ptr,
        show down sp 8 + 8 = sp from BitVec.sub_add_cancel sp 8, ptr]
    · by_cases h5 : regIdx = 5
      · subst regIdx
        rw [e3.regs 5, popValue e2]
      · rw [e3.regs regIdx, popOther e2 regIdx h5 h4, e1.other regIdx h5, e0.other regIdx h4]
  · apply top.above (Nat.le_refl _)
    intro x lo hi
    have bot := room.lo
    apply path.byte x (.inl hi)
    unfold area
    rw [room.downNat 8 (by decide)]
    omega

theorem idlePollOnceMissCont {K : Nat → Prop}
    (o : Ordinary r) (hw : Hardware r) (h : Here r k (rootOf cur) 0x201e60)
    (ptr : R r k 4 = sp) (room : Room sp 232) (top : Contains (M r k) sp ret)
    (low : ret.toNat < 2^32) (roots : Roots r k cur)
    (plan : Trail r k (k + 4) stackByte → MissPlanCont r (k + 4) cur K) :
    ∃ m, Missed r k (m + 10) (rootOf cur) sp ret ∧
      Trail r m (m + 10) (localStack sp) ∧ K m := by
  have room8 := room.weaken (by decide : 8 ≤ 232)
  obtain ⟨prep, regs, top4⟩ := idlePollOncePrep o h ptr room8 top
  have bot := room.lo
  have prepLocal : Trail r k (k + 4) (localStack sp) := prep.trail.widen (fun y hit => by
    unfold area at hit; unfold localStack; rw [room.downNat 8 (by decide)] at hit; omega)
  have prepStack : Trail r k (k + 4) stackByte := prepLocal.widen (stackBound room.hi)
  have roots4 := roots.move prepLocal (by intro y hit; have := hit.1; omega)
  obtain ⟨m, miss, dLocal, hKm⟩ := pickNextMissCont o hw prep.atEnd ((regs 4).trans ptr) room top4
    low roots4 (plan prepStack)
  refine ⟨m, ⟨⟨miss.atEnd, prepLocal.trans miss.trail⟩, Nat.lt_trans (by omega) miss.strict,
    miss.ptr, miss.resultNone, fun j cj ne4 => (miss.saved j cj ne4).trans (regs j)⟩, dLocal, hKm⟩

def idleHeadWords (r : KernelRun) (entry : Nat) (ret : Word) : List Word :=
  [R r entry 3, R r entry 5, ret]

theorem idleHeadPush (o : Ordinary r) (h : Here r k root 0x201f00)
    (room : Room sp 32) (ptr : R r k 4 = sp) (top : Contains (M r k) sp ret) :
    Walk r k (k + 5) root 0x201f10 (localStack sp) ∧
    R r (k + 5) 4 = down sp 24 ∧
    (∀ j, callee j → j ≠ 4 → j ≠ 5 → R r (k + 5) j = R r k j) ∧
    Words (M r (k + 5)) (down sp 16) (idleHeadWords r k ret) := by
  have w0 : Words (M r k) (R r k 4) [ret] := by rw [ptr]; exact ⟨top, True.intro⟩
  have bot := room.lo
  have a0 : R r k 4 - 8 = down sp 8 := by rw [ptr]; rfl
  have u0 : Pushed r k root 0x201f01 (R r k 4 - 8) (R r k 5) :=
    push o h.dest rfl (by rw [a0]; exact room.push h.bank 8 (by decide))
      0x55 (by unfold PushOpcode; decide) bytes201f00
  have e0 := pushed h.bank u0
  have w1 := u0.words w0
  have p0 := e0.ptr.trans a0
  have t0 : Trail r k (k + 1) (localStack sp) := e0.trail.widen (fun y hit => by
    unfold area at hit; unfold localStack; rw [a0, room.downNat 8 (by decide)] at hit; omega)
  have e1 := op201f01 o e0.atEnd
  have w2 : Words (M r (k + 2)) (R r (k + 2) 4) [R r k 5, ret] :=
    w1.survive ⟨Above.plain e1.trail.below, e1.other 4 (by decide)⟩
  have p1 := (e1.other 4 (by decide)).trans p0
  have t1 : Trail r (k + 1) (k + 2) (localStack sp) := e1.trail.widen (fun _ hit => False.elim hit)
  have a2 : R r (k + 2) 4 - 8 = down sp 16 := by rw [p1]; exact downSub sp 8 8
  have u2 : Pushed r (k + 2) root 0x201f05 (R r (k + 2) 4 - 8) (R r (k + 2) 3) :=
    push o e1.atEnd.dest rfl (by rw [a2]; exact room.push e1.atEnd.bank 16 (by decide))
      0x53 (by unfold PushOpcode; decide) bytes201f04
  have e2 := pushed e1.atEnd.bank u2
  have w3 := u2.words w2
  rw [e1.other 3 (by decide), e0.other 3 (by decide)] at w3
  have p2 := e2.ptr.trans a2
  have t2 : Trail r (k + 2) (k + 3) (localStack sp) := e2.trail.widen (fun y hit => by
    unfold area at hit; unfold localStack; rw [a2, room.downNat 16 (by decide)] at hit; omega)
  have a3 : R r (k + 3) 4 - 8 = down sp 24 := by rw [p2]; exact downSub sp 16 8
  have e3 := op201f05 o e2.atEnd (a := down sp 24) a3 (room.push e2.atEnd.bank 24 (by decide))
  have t3 : Trail r (k + 3) (k + 4) (localStack sp) := e3.trail.widen (fun y hit => by
    unfold area at hit; unfold localStack; rw [room.downNat 24 (by decide)] at hit; omega)
  have e4 := op201f06 o e3.atEnd
  have t4 : Trail r (k + 4) (k + 5) (localStack sp) := e4.trail.widen (fun _ hit => False.elim hit)
  have words5 : Words (M r (k + 5)) (down sp 16) (idleHeadWords r k ret) := by
    have w3' : Words (M r (k + 3)) (down sp 16) (idleHeadWords r k ret) := by
      rw [← p2]; exact w3
    apply w3'.above
    intro x lo hi
    rw [room.downNat 16 (by decide)] at lo
    exact (e3.trail.after e4.trail).byte x (.inl hi) (by
      unfold area; rw [room.downNat 24 (by decide)]; omega)
  refine ⟨⟨e4.atEnd, (((t0.trans t1).trans t2).trans t3).trans t4⟩, ?_, ?_, words5⟩
  · rw [e4.regs 4, e3.ptr]
  · intro j _ ne4 ne5
    rw [e4.regs j, e3.other j ne4, e2.other j ne4, e1.other j ne5, e0.other j ne4]

theorem idleHeadPop (o : Ordinary r) (h : Here r k root 0x201f1d)
    (ptr : R r k 4 = down sp 24) (bx : R r k 3 = idx nxt) (entry : Nat)
    (words : Words (M r k) (down sp 16) (idleHeadWords r entry ret)) (low : ret.toNat < 2^32)
    (hiRegs : ∀ j, callee j → j ≠ 3 → j ≠ 4 → j ≠ 5 → R r k j = R r entry j) :
    Walk r k (k + 5) root ret noWrite ∧ R r (k + 5) 4 = sp + 8 ∧
      R r (k + 5) 0 = idx nxt ∧ (∀ j, callee j → j ≠ 4 → R r (k + 5) j = R r entry j) := by
  have e0 := op201f1d o h
  have e1 := op201f1f o e0.atEnd
  have ptr2 : R r (k + 2) 4 = down sp 16 := by
    rw [e1.val, e0.other 4 (by decide), ptr]
    simp only [down, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    exact congrArg (sp + ·) (by decide)
  have ax2 : R r (k + 2) 0 = idx nxt := by
    rw [e1.other 0 (by decide), e0.val, bx, idxExt]
  have w0 : Words (M r (k + 2)) (down sp 16) (idleHeadWords r entry ret) :=
    words.above (.plain (e0.trail.trans e1.trail).below)
  unfold idleHeadWords at w0
  have u2 := op201f23 o e1.atEnd ptr2 w0.first
  have e2 := sameWalk e1.atEnd.bank u2.toNext
  have w1 := w0.shift u2.below
  have u3 := op201f24 o e2.atEnd u2.ptr w1.first
  have e3 := sameWalk e2.atEnd.bank u3.toNext
  have w2 := w1.shift u3.below
  have e4 := op201f25 o e3.atEnd u3.ptr w2.first low
  have path := (((e0.trail.trans e1.trail).trans e2.trail).trans e3.trail).trans e4.trail
  refine ⟨⟨e4.atEnd, path⟩, ?_, ?_, ?_⟩
  · rw [e4.val]
    simp only [down, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    exact congrArg (sp + ·) (by decide)
  · rw [e4.other 0 (by decide), popOther u3 0 (by decide) (by decide),
      popOther u2 0 (by decide) (by decide), ax2]
  · intro j good ne4
    have split : ∀ j : BitVec 5, callee j → j ≠ 4 →
        j = 3 ∨ j = 5 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 := by decide +kernel
    rcases split j good ne4 with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [e4.other 3 (by decide), popOther u3 3 (by decide) (by decide), popValue u2]
    · rw [e4.other 5 (by decide), popValue u3]
    · rw [e4.other 12 (by decide), popOther u3 12 (by decide) (by decide),
        popOther u2 12 (by decide) (by decide), e1.other 12 (by decide), e0.other 12 (by decide)]
      exact hiRegs 12 good (by decide) (by decide) (by decide)
    · rw [e4.other 13 (by decide), popOther u3 13 (by decide) (by decide),
        popOther u2 13 (by decide) (by decide), e1.other 13 (by decide), e0.other 13 (by decide)]
      exact hiRegs 13 good (by decide) (by decide) (by decide)
    · rw [e4.other 14 (by decide), popOther u3 14 (by decide) (by decide),
        popOther u2 14 (by decide) (by decide), e1.other 14 (by decide), e0.other 14 (by decide)]
      exact hiRegs 14 good (by decide) (by decide) (by decide)
    · rw [e4.other 15 (by decide), popOther u3 15 (by decide) (by decide),
        popOther u2 15 (by decide) (by decide), e1.other 15 (by decide), e0.other 15 (by decide)]
      exact hiRegs 15 good (by decide) (by decide) (by decide)

def IdleLoopPlan (r : KernelRun) (cur : Option Slot) (stop : Nat) (nxt : Slot)
    (ans : Option Word) (Post : Nat → Nat → Prop) : Nat → Nat → Prop
  | 0, k => Trail r k (k + 5) stackByte → Plan r (k + 5) cur stop nxt ans Post
  | n + 1, k =>
      Trail r k (k + 17) stackByte →
        MissScan r cur
          (fun m => Trail r m (m + 13) stackByte →
            IdleLoopPlan r cur stop nxt ans Post n (m + 13))
          16 (k + 17)

def IdleHeadPlan (r : KernelRun) (k : Nat) (cur : Option Slot) (rounds stop : Nat)
    (nxt : Slot) (ans : Option Word) (Post : Nat → Nat → Prop := fun _ _ => True) : Prop :=
  Trail r k (k + 5) stackByte → IdleLoopPlan r cur stop nxt ans Post rounds (k + 5)

theorem idlePollLoop {Post : Nat → Nat → Prop} (o : Ordinary r) (hw : Hardware r)
    (h : Here r k (rootOf cur) 0x201f10)
    (ptr : R r k 4 = down sp 24) (room : Room sp 264) (roots : Roots r k cur)
    (rounds : Nat) (plan : IdleLoopPlan r cur stop nxt ans Post rounds k) :
    ∃ l, Walk r k l (rootOf cur) 0x201f1d (pickWrites (down sp 24) nxt ans) ∧
      Tested r l nxt ans ∧ R r l 4 = down sp 24 ∧ R r l 3 = idx nxt ∧
      (∀ j, callee j → j ≠ 3 → j ≠ 4 → R r l j = R r k j) ∧
      (ans.isSome → AfterRetry r k l Post) := by
  induction rounds generalizing k with
  | zero =>
    have bot := room.lo
    have c0 := op201f10 o h (a := down sp 32) (by rw [ptr]; exact downSub sp 24 8)
      (room.push h.bank 32 (by decide))
    have c0Local : Trail r k (k + 1) (localStack (down sp 24)) := c0.trail.widen (fun y hit => by
      unfold area at hit; unfold localStack
      rw [room.downNat 32 (by decide)] at hit
      rw [room.downNat 24 (by decide)]
      omega)
    have roomOnce : Room (down sp 32) 232 := room.more 32 (by decide)
    obtain ⟨prep, regsPrep, top5⟩ := idlePollOncePrep o c0.atEnd c0.ptr
      (roomOnce.weaken (by decide)) c0.top
    have prepLocal : Trail r (k + 1) (k + 5) (localStack (down sp 24)) :=
      prep.trail.widen (fun y hit => by
        have h40 := room.downNat 40 (by decide)
        have h24 := room.downNat 24 (by decide)
        have hd : down (down sp 32) 8 = down sp 40 := downSub sp 32 8
        rw [hd] at hit
        unfold area at hit; unfold localStack; omega)
    have toPick : Trail r k (k + 5) (localStack (down sp 24)) := c0Local.trans prepLocal
    have toPickStack : Trail r k (k + 5) stackByte :=
      toPick.widen (stackBound (room.more 24 (by decide)).hi)
    have roots5 := roots.move toPick (by intro y hit; have := hit.1; omega)
    obtain ⟨l, picked⟩ := pickNext o hw prep.atEnd ((regsPrep 4).trans c0.ptr) roomOnce top5
      (by decide) roots5 (plan toPickStack)
    have e0 := op201f15 o picked.atEnd
    have e1 := op201f18 o e0.atEnd
    have z0 : Z r (l + 1) = false := by
      rw [e0.zero, picked.resultIndex, keyLow, decide_eq_false (keyNe nxt)]
    have e2 := op201f1b o e1.atEnd false (e1.zero.trans z0)
    have tail3 := (e0.trail.trans e1.trail).trans e2.trail
    have pkLocal : Trail r (k + 5) l (pickWrites (down sp 24) nxt ans) :=
      picked.trail.widen (fun y hit => by
        rcases hit with ⟨lo, hi⟩ | hr
        · left; unfold localStack
          rw [room.downNat 32 (by decide)] at hi
          rw [room.downNat 24 (by decide)]
          exact ⟨lo, by omega⟩
        · exact .inr hr)
    have fullTrail : Trail r k (l + 3) (pickWrites (down sp 24) nxt ans) :=
      ((toPick.widen (fun _ => Or.inl)).trans pkLocal).after tail3
    have regKeep (regIdx : BitVec 5) (ok : callee regIdx) (ne3 : regIdx ≠ 3) (ne4 : regIdx ≠ 4) :
        R r (l + 3) regIdx = R r k regIdx := by
      rw [e2.regs regIdx, e1.other regIdx ne3, e0.regs regIdx,
        picked.saved regIdx ok ne4, regsPrep regIdx, c0.other regIdx ne4]
    refine ⟨l + 3, ⟨e2.atEnd, fullTrail⟩,
      picked.toTested.move tail3 (fun _ bad => False.elim bad), ?_, ?_, regKeep,
      fun hs => ((picked.retry hs).before toPickStack).after
        (tail3.widen (fun _ bad => False.elim bad))⟩
    · rw [e2.regs 4, e1.other 4 (by decide), e0.regs 4, picked.ptr,
        show down sp 32 = down sp 24 - 8 from (downSub sp 24 8).symm, BitVec.sub_add_cancel]
    · rw [e2.regs 3, e1.val, z0, e0.regs 0, picked.resultIndex]
      exact idxExt nxt
  | succ n ih =>
    have bot := room.lo
    have c0 := op201f10 o h (a := down sp 32) (by rw [ptr]; exact downSub sp 24 8)
      (room.push h.bank 32 (by decide))
    have c0Local : Trail r k (k + 1) (localStack (down sp 24)) := c0.trail.widen (fun y hit => by
      unfold area at hit; unfold localStack
      rw [room.downNat 32 (by decide)] at hit
      rw [room.downNat 24 (by decide)]
      omega)
    have c0Stack : Trail r k (k + 1) stackByte :=
      c0Local.widen (stackBound (room.more 24 (by decide)).hi)
    have roomOnce : Room (down sp 32) 232 := room.more 32 (by decide)
    have roots1 := roots.move c0Local (by intro y hit; have := hit.1; omega)
    have oncePlan : Trail r (k + 1) (k + 1 + 4) stackByte →
        MissPlanCont r (k + 1 + 4) cur
          (fun m => Trail r m (m + 13) stackByte →
            IdleLoopPlan r cur stop nxt ans Post n (m + 13)) :=
      fun tPrep tStart => plan ((c0Stack.trans tPrep).trans tStart)
    obtain ⟨m, miss, dLocal, hKm⟩ := idlePollOnceMissCont o hw c0.atEnd c0.ptr roomOnce c0.top
      (by decide) roots1 oncePlan
    have e0 := op201f15 o miss.atEnd
    have e1 := op201f18 o e0.atEnd
    have z0 : Z r (m + 10 + 1) = true := by
      rw [e0.zero, miss.resultNone]; decide
    have e2 := op201f1b o e1.atEnd true (e1.zero.trans z0)
    have tail3 := (e0.trail.trans e1.trail).trans e2.trail
    have missLocal : Trail r (k + 1) (m + 10) (localStack (down sp 24)) :=
      miss.trail.widen (fun y ⟨lo, hi⟩ => by
        unfold localStack
        rw [room.downNat 32 (by decide)] at hi
        rw [room.downNat 24 (by decide)]
        exact ⟨lo, by omega⟩)
    have roundLocal : Trail r k (m + 13) (localStack (down sp 24)) :=
      (c0Local.trans missLocal).after tail3
    have roundStack : Trail r k (m + 13) stackByte :=
      roundLocal.widen (stackBound (room.more 24 (by decide)).hi)
    have endStack : Trail r m (m + 13) stackByte :=
      (dLocal.after tail3).widen (stackBound roomOnce.hi)
    have ptrNext : R r (m + 13) 4 = down sp 24 := by
      rw [e2.regs 4, e1.other 4 (by decide), e0.regs 4, miss.ptr,
        show down sp 32 = down sp 24 - 8 from (downSub sp 24 8).symm, BitVec.sub_add_cancel]
    have rootsNext := roots.move roundLocal (by intro y hit; have := hit.1; omega)
    have regRound (regIdx : BitVec 5) (ok : callee regIdx) (ne3 : regIdx ≠ 3) (ne4 : regIdx ≠ 4) :
        R r (m + 13) regIdx = R r k regIdx := by
      rw [e2.regs regIdx, e1.other regIdx ne3, e0.regs regIdx,
        miss.saved regIdx ok ne4, c0.other regIdx ne4]
    obtain ⟨l, wRest, tRest, ptrL, bxL, regsL, postL⟩ :=
      ih e2.atEnd ptrNext rootsNext (hKm endStack)
    refine ⟨l, ⟨wRest.atEnd, (roundLocal.widen (fun _ => Or.inl)).trans wRest.trail⟩,
      tRest, ptrL, bxL, fun regIdx ok ne3 ne4 =>
        (regsL regIdx ok ne3 ne4).trans (regRound regIdx ok ne3 ne4),
      fun hs => (postL hs).before roundStack⟩

end Sched
open Sched

theorem idlePollHead {cur : Option Sched.Slot} {rounds stop : Nat} {nxt : Sched.Slot}
    {ans : Option Word} {Post : Nat → Nat → Prop}
    (o : Ordinary r) (hw : Hardware r) (h : Here r k (rootOf cur) 0x201f00)
    (ptr : R r k 4 = sp) (room : Room sp 264) (top : Contains (M r k) sp ret)
    (low : ret.toNat < 2^32) (roots : Roots r k cur)
    (plan : IdleHeadPlan r k cur rounds stop nxt ans Post) :
    ∃ l, Picked r k l (rootOf cur) sp ret nxt ans Post := by
  have room32 := room.weaken (by decide : 32 ≤ 264)
  obtain ⟨prep, ptr5, hiRegs, words5⟩ := idleHeadPush o h room32 ptr top
  have prepStack : Trail r k (k + 5) stackByte := prep.trail.widen (stackBound room.hi)
  have roots5 := roots.move prep.trail (by intro y hit; have := hit.1; omega)
  obtain ⟨l, wLoop, tested, ptrL, bxL, regsL, postL⟩ :=
    idlePollLoop o hw prep.atEnd ptr5 room roots5 rounds (plan prepStack)
  have wordsL : Words (M r l) (down sp 16) (idleHeadWords r k ret) := by
    apply words5.above
    intro x lo hi
    have bot := room.lo
    rw [room.downNat 16 (by decide)] at lo
    apply wLoop.trail.byte x (.inl hi)
    rintro (⟨_, lt⟩ | ⟨_, hit⟩)
    · rw [room.downNat 24 (by decide)] at lt; omega
    · have := highOrLow hit; omega
  have hiRegsL : ∀ j, callee j → j ≠ 3 → j ≠ 4 → j ≠ 5 → R r l j = R r k j :=
    fun j cj ne3 ne4 ne5 => (regsL j cj ne3 ne4).trans (hiRegs j cj ne4 ne5)
  obtain ⟨ep, ptrE, axE, savedE⟩ := idleHeadPop o wLoop.atEnd ptrL bxL k wordsL low hiRegsL
  have loopWrites : Trail r (k + 5) l (pickWrites sp nxt ans) :=
    wLoop.trail.widen (fun y hit => by
      rcases hit with ⟨lo, hi⟩ | hr
      · left; unfold localStack
        have bot := room.lo
        rw [room.downNat 24 (by decide)] at hi
        exact ⟨lo, by omega⟩
      · exact .inr hr)
  refine ⟨l + 5, ⟨ep.atEnd, ((prep.trail.widen (fun _ => Or.inl)).trans loopWrites).after ep.trail⟩,
    tested.move ep.trail (fun _ bad => False.elim bad), ptrE, axE, savedE,
    fun hs => ((postL hs).before prepStack).after (ep.trail.widen (fun _ bad => False.elim bad))⟩

theorem idlePollHeadUntilWake {cur : Option Sched.Slot} {nxt : Sched.Slot} {rv : Word}
    {Post : Nat → Nat → Prop} {wakeAt : Nat}
    (o : Ordinary r) (hw : Hardware r) (h : Here r k (rootOf cur) 0x201f00)
    (ptr : R r k 4 = sp) (room : Room sp 264) (top : Contains (M r k) sp ret)
    (low : ret.toNat < 2^32) (roots : Roots r k cur)
    (others : ∀ s : Sched.Slot, s ≠ nxt → Miss r k cur s)
    (blk : D r k (field nxt 688) 32 = 2) (ne : rv ≠ Sched.block)
    (beforeWake : ∀ u, Trail r k u stackByte → u < wakeAt →
      CallbackAt r u (retryRoot cur (serviceSwitch r k cur nxt)) nxt Sched.block)
    (afterWake : ∀ u, Trail r k u stackByte → wakeAt ≤ u →
      CallbackAt r u (retryRoot cur (serviceSwitch r k cur nxt)) nxt rv Post) :
    ∃ l, Picked r k l (rootOf cur) sp ret nxt (some rv) Post := by
  have room32 := room.weaken (by decide : 32 ≤ 264)
  have bot := room.lo
  obtain ⟨prep, ptr5, hiRegs, words5⟩ := idleHeadPush o h room32 ptr top
  have prepStack : Trail r k (k + 5) stackByte := prep.trail.widen (stackBound room.hi)
  have roots5 := roots.move prep.trail (by intro y hit; have := hit.1; omega)
  have loopAux : ∀ bound kL, wakeAt - kL ≤ bound →
      Trail r k kL stackByte → Here r kL (rootOf cur) 0x201f10 →
      R r kL 4 = down sp 24 → Roots r kL cur →
      ∃ l, Walk r kL l (rootOf cur) 0x201f1d (pickWrites (down sp 24) nxt (some rv)) ∧
        Tested r l nxt (some rv) ∧ R r l 4 = down sp 24 ∧ R r l 3 = idx nxt ∧
        (∀ j, callee j → j ≠ 3 → j ≠ 4 → R r l j = R r kL j) ∧
        AfterRetry r kL l Post := by
    intro bound
    induction bound with
    | zero =>
      intro kL hbd trL hL ptrL rootsL
      have c0 := op201f10 o hL (a := down sp 32) (by rw [ptrL]; exact downSub sp 24 8)
        (room.push hL.bank 32 (by decide))
      have c0Local : Trail r kL (kL + 1) (localStack (down sp 24)) := c0.trail.widen (fun y hit => by
        unfold area at hit; unfold localStack
        rw [room.downNat 32 (by decide)] at hit; rw [room.downNat 24 (by decide)]; omega)
      have roomOnce : Room (down sp 32) 232 := room.more 32 (by decide)
      obtain ⟨prepO, regsPrep, top5⟩ := idlePollOncePrep o c0.atEnd c0.ptr
        (roomOnce.weaken (by decide)) c0.top
      have prepLocal : Trail r (kL + 1) (kL + 5) (localStack (down sp 24)) :=
        prepO.trail.widen (fun y hit => by
          have h40 := room.downNat 40 (by decide)
          have h24 := room.downNat 24 (by decide)
          have hd : down (down sp 32) 8 = down sp 40 := downSub sp 32 8
          rw [hd] at hit; unfold area at hit; unfold localStack; omega)
      have toPick : Trail r kL (kL + 5) (localStack (down sp 24)) := c0Local.trans prepLocal
      have toPickStack : Trail r kL (kL + 5) stackByte :=
        toPick.widen (stackBound (room.more 24 (by decide)).hi)
      have toPick0 : Trail r k (kL + 5) stackByte := trL.trans toPickStack
      have rootsP := rootsL.move toPick (by intro y hit; have := hit.1; omega)
      have swEq : serviceSwitch r (kL + 5) cur nxt = serviceSwitch r k cur nxt := rfl
      have blkP : D r (kL + 5) (field nxt 688) 32 = 2 := by
        rw [toPick0.read _ _ (by rw [fieldNat _ (by decide)]; omega)
          (by unfold area stackByte; rw [fieldNat _ (by decide)]; intros; omega), blk]
      have othersP : ∀ s : Sched.Slot, s ≠ nxt → Miss r (kL + 5) cur s := by
        intro s hne
        have ms := others s hne
        have eqS : D r (kL + 5) (field s 688) 32 = D r k (field s 688) 32 :=
          toPick0.read _ _ (by rw [fieldNat _ (by decide)]; omega)
            (by unfold area stackByte; rw [fieldNat _ (by decide)]; intros; omega)
        exact ⟨by rw [eqS]; exact ms.1, fun hb => (ms.2 (eqS.symm.trans hb)).move toPick0⟩
      obtain ⟨l, res⟩ := pickNextWakeOrMiss (wakeAt := wakeAt) o hw prepO.atEnd
        ((regsPrep 4).trans c0.ptr) roomOnce top5 (by decide) rootsP othersP blkP ne
        (fun u trU hlt => swEq.symm ▸ beforeWake u (toPick0.trans trU) hlt)
        (fun u trU hge => swEq.symm ▸ afterWake u (toPick0.trans trU) hge)
      rcases res with ⟨_, hLt⟩ | picked
      · omega
      · have e0 := op201f15 o picked.atEnd
        have e1 := op201f18 o e0.atEnd
        have z0 : Z r (l + 1) = false := by
          rw [e0.zero, picked.resultIndex, keyLow, decide_eq_false (keyNe nxt)]
        have e2 := op201f1b o e1.atEnd false (e1.zero.trans z0)
        have tail3 := (e0.trail.trans e1.trail).trans e2.trail
        have pkLocal : Trail r (kL + 5) l (pickWrites (down sp 24) nxt (some rv)) :=
          picked.trail.widen (fun y hit => by
            rcases hit with ⟨lo, hi⟩ | hr
            · left; unfold localStack
              rw [room.downNat 32 (by decide)] at hi; rw [room.downNat 24 (by decide)]
              exact ⟨lo, by omega⟩
            · exact .inr hr)
        have fullTrail : Trail r kL (l + 3) (pickWrites (down sp 24) nxt (some rv)) :=
          ((toPick.widen (fun _ => Or.inl)).trans pkLocal).after tail3
        refine ⟨l + 3, ⟨e2.atEnd, fullTrail⟩,
          picked.toTested.move tail3 (fun _ bad => False.elim bad), ?_, ?_, ?_,
          ((picked.retry rfl).before toPickStack).after (tail3.widen (fun _ bad => False.elim bad))⟩
        · rw [e2.regs 4, e1.other 4 (by decide), e0.regs 4, picked.ptr,
            show down sp 32 = down sp 24 - 8 from (downSub sp 24 8).symm, BitVec.sub_add_cancel]
        · rw [e2.regs 3, e1.val, z0, e0.regs 0, picked.resultIndex]; exact idxExt nxt
        · intro regIdx ok ne3 ne4
          rw [e2.regs regIdx, e1.other regIdx ne3, e0.regs regIdx,
            picked.saved regIdx ok ne4, regsPrep regIdx, c0.other regIdx ne4]
    | succ b ih =>
      intro kL hbd trL hL ptrL rootsL
      have c0 := op201f10 o hL (a := down sp 32) (by rw [ptrL]; exact downSub sp 24 8)
        (room.push hL.bank 32 (by decide))
      have c0Local : Trail r kL (kL + 1) (localStack (down sp 24)) := c0.trail.widen (fun y hit => by
        unfold area at hit; unfold localStack
        rw [room.downNat 32 (by decide)] at hit; rw [room.downNat 24 (by decide)]; omega)
      have roomOnce : Room (down sp 32) 232 := room.more 32 (by decide)
      obtain ⟨prepO, regsPrep, top5⟩ := idlePollOncePrep o c0.atEnd c0.ptr
        (roomOnce.weaken (by decide)) c0.top
      have prepLocal : Trail r (kL + 1) (kL + 5) (localStack (down sp 24)) :=
        prepO.trail.widen (fun y hit => by
          have h40 := room.downNat 40 (by decide)
          have h24 := room.downNat 24 (by decide)
          have hd : down (down sp 32) 8 = down sp 40 := downSub sp 32 8
          rw [hd] at hit; unfold area at hit; unfold localStack; omega)
      have toPick : Trail r kL (kL + 5) (localStack (down sp 24)) := c0Local.trans prepLocal
      have toPickStack : Trail r kL (kL + 5) stackByte :=
        toPick.widen (stackBound (room.more 24 (by decide)).hi)
      have toPick0 : Trail r k (kL + 5) stackByte := trL.trans toPickStack
      have rootsP := rootsL.move toPick (by intro y hit; have := hit.1; omega)
      have swEq : serviceSwitch r (kL + 5) cur nxt = serviceSwitch r k cur nxt := rfl
      have blkP : D r (kL + 5) (field nxt 688) 32 = 2 := by
        rw [toPick0.read _ _ (by rw [fieldNat _ (by decide)]; omega)
          (by unfold area stackByte; rw [fieldNat _ (by decide)]; intros; omega), blk]
      have othersP : ∀ s : Sched.Slot, s ≠ nxt → Miss r (kL + 5) cur s := by
        intro s hne
        have ms := others s hne
        have eqS : D r (kL + 5) (field s 688) 32 = D r k (field s 688) 32 :=
          toPick0.read _ _ (by rw [fieldNat _ (by decide)]; omega)
            (by unfold area stackByte; rw [fieldNat _ (by decide)]; intros; omega)
        exact ⟨by rw [eqS]; exact ms.1, fun hb => (ms.2 (eqS.symm.trans hb)).move toPick0⟩
      obtain ⟨l, res⟩ := pickNextWakeOrMiss (wakeAt := wakeAt) o hw prepO.atEnd
        ((regsPrep 4).trans c0.ptr) roomOnce top5 (by decide) rootsP othersP blkP ne
        (fun u trU hlt => swEq.symm ▸ beforeWake u (toPick0.trans trU) hlt)
        (fun u trU hge => swEq.symm ▸ afterWake u (toPick0.trans trU) hge)
      rcases res with ⟨miss, hLt⟩ | picked
      · have e0 := op201f15 o miss.atEnd
        have e1 := op201f18 o e0.atEnd
        have z0 : Z r (l + 1) = true := by rw [e0.zero, miss.resultNone]; decide
        have e2 := op201f1b o e1.atEnd true (e1.zero.trans z0)
        have tail3 := (e0.trail.trans e1.trail).trans e2.trail
        have missLocal : Trail r (kL + 5) l (localStack (down sp 24)) :=
          miss.trail.widen (fun y ⟨lo, hi⟩ => by
            unfold localStack; rw [room.downNat 32 (by decide)] at hi
            rw [room.downNat 24 (by decide)]; exact ⟨lo, by omega⟩)
        have roundLocal : Trail r kL (l + 3) (localStack (down sp 24)) :=
          (toPick.trans missLocal).after tail3
        have roundStack : Trail r kL (l + 3) stackByte :=
          roundLocal.widen (stackBound (room.more 24 (by decide)).hi)
        have ptrNext : R r (l + 3) 4 = down sp 24 := by
          rw [e2.regs 4, e1.other 4 (by decide), e0.regs 4, miss.ptr,
            show down sp 32 = down sp 24 - 8 from (downSub sp 24 8).symm, BitVec.sub_add_cancel]
        have rootsNext := rootsL.move roundLocal (by intro y hit; have := hit.1; omega)
        have regRound (regIdx : BitVec 5) (ok : callee regIdx) (ne3 : regIdx ≠ 3) (ne4 : regIdx ≠ 4) :
            R r (l + 3) regIdx = R r kL regIdx := by
          rw [e2.regs regIdx, e1.other regIdx ne3, e0.regs regIdx,
            miss.saved regIdx ok ne4, regsPrep regIdx, c0.other regIdx ne4]
        have hStrict := miss.strict
        obtain ⟨lEnd, wRest, tRest, ptrEnd, bxEnd, regsEnd, postEnd⟩ :=
          ih (l + 3) (by omega) (trL.trans roundStack) e2.atEnd ptrNext rootsNext
        exact ⟨lEnd, ⟨wRest.atEnd, (roundLocal.widen (fun _ => Or.inl)).trans wRest.trail⟩,
          tRest, ptrEnd, bxEnd,
          fun regIdx ok ne3 ne4 => (regsEnd regIdx ok ne3 ne4).trans (regRound regIdx ok ne3 ne4),
          postEnd.before roundStack⟩
      · have e0 := op201f15 o picked.atEnd
        have e1 := op201f18 o e0.atEnd
        have z0 : Z r (l + 1) = false := by
          rw [e0.zero, picked.resultIndex, keyLow, decide_eq_false (keyNe nxt)]
        have e2 := op201f1b o e1.atEnd false (e1.zero.trans z0)
        have tail3 := (e0.trail.trans e1.trail).trans e2.trail
        have pkLocal : Trail r (kL + 5) l (pickWrites (down sp 24) nxt (some rv)) :=
          picked.trail.widen (fun y hit => by
            rcases hit with ⟨lo, hi⟩ | hr
            · left; unfold localStack
              rw [room.downNat 32 (by decide)] at hi; rw [room.downNat 24 (by decide)]
              exact ⟨lo, by omega⟩
            · exact .inr hr)
        have fullTrail : Trail r kL (l + 3) (pickWrites (down sp 24) nxt (some rv)) :=
          ((toPick.widen (fun _ => Or.inl)).trans pkLocal).after tail3
        refine ⟨l + 3, ⟨e2.atEnd, fullTrail⟩,
          picked.toTested.move tail3 (fun _ bad => False.elim bad), ?_, ?_, ?_,
          ((picked.retry rfl).before toPickStack).after (tail3.widen (fun _ bad => False.elim bad))⟩
        · rw [e2.regs 4, e1.other 4 (by decide), e0.regs 4, picked.ptr,
            show down sp 32 = down sp 24 - 8 from (downSub sp 24 8).symm, BitVec.sub_add_cancel]
        · rw [e2.regs 3, e1.val, z0, e0.regs 0, picked.resultIndex]; exact idxExt nxt
        · intro regIdx ok ne3 ne4
          rw [e2.regs regIdx, e1.other regIdx ne3, e0.regs regIdx,
            picked.saved regIdx ok ne4, regsPrep regIdx, c0.other regIdx ne4]
  obtain ⟨l, wLoop, tested, ptrL, bxL, regsL, postL⟩ :=
    loopAux (wakeAt - (k + 5)) (k + 5) (Nat.le_refl _) prepStack prep.atEnd ptr5 roots5
  have wordsL : Words (M r l) (down sp 16) (idleHeadWords r k ret) := by
    apply words5.above
    intro x lo hi
    rw [room.downNat 16 (by decide)] at lo
    apply wLoop.trail.byte x (.inl hi)
    rintro (⟨_, lt⟩ | ⟨_, hit⟩)
    · rw [room.downNat 24 (by decide)] at lt; omega
    · have := highOrLow hit; omega
  have hiRegsL : ∀ j, callee j → j ≠ 3 → j ≠ 4 → j ≠ 5 → R r l j = R r k j :=
    fun j cj ne3 ne4 ne5 => (regsL j cj ne3 ne4).trans (hiRegs j cj ne4 ne5)
  obtain ⟨ep, ptrE, axE, savedE⟩ := idleHeadPop o wLoop.atEnd ptrL bxL k wordsL low hiRegsL
  have loopWrites : Trail r (k + 5) l (pickWrites sp nxt (some rv)) :=
    wLoop.trail.widen (fun y hit => by
      rcases hit with ⟨lo, hi⟩ | hr
      · left; unfold localStack
        rw [room.downNat 24 (by decide)] at hi
        exact ⟨lo, by omega⟩
      · exact .inr hr)
  refine ⟨l + 5, ⟨ep.atEnd, ((prep.trail.widen (fun _ => Or.inl)).trans loopWrites).after ep.trail⟩,
    tested.move ep.trail (fun _ bad => False.elim bad), ptrE, axE, savedE,
    fun _ => (postL.before prepStack).after (ep.trail.widen (fun _ bad => False.elim bad))⟩

end JobChannel.HTTPS.Agent.Low
