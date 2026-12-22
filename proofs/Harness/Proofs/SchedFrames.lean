import Harness.Proofs.PickNextBase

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
variable {cur old : Option Slot} {j stop : Nat} {nxt : Slot} {rv : Word}
theorem popValue (u : Popped r k root q sp d w) : R r (k+1) d = w := u.val

theorem popOther (u : Popped r k root q sp d w) (j : BitVec 5) (ne : j ≠ d) (sp : j ≠ 4) :
    R r (k+1) j = R r k j := u.regs j ne sp

def pickWords (r : KernelRun) (entry : Nat) (ret : Word) : List Word :=
  [R r entry 3,R r entry 12,R r entry 13,R r entry 14,R r entry 15,R r entry 5,ret]

theorem pickPush (o : Ordinary r) (h : Here r k root 0x208510)
    (room : Room sp 80) (ptr : R r k 4 = sp) (top : Contains (M r k) sp ret) :
    Walk r k (k+7) root 0x20851d (localStack sp) ∧
    R r (k+7) 4 = down sp 48 ∧ R r (k+7) 5 = down sp 8 ∧
    R r (k+7) 7 = R r k 7 ∧
    Words (M r (k+7)) (down sp 48) (pickWords r k ret) := by
  have w0 : Words (M r k) (R r k 4) [ret] := by rw [ptr]; exact ⟨top,True.intro⟩
  have bot := room.lo
  have a0 : R r k 4 - 8 = down sp 8 := by rw [ptr]; rfl
  have u0 : Pushed r k root 0x208511 (R r k 4 - 8) (R r k 5) :=
    push o h.dest rfl (by rw [a0]; exact room.push h.bank 8 (by decide))
      0x55 (by unfold PushOpcode; decide) bytes208510
  have e0 := pushed h.bank u0
  have w1 := u0.words w0
  have p0 := e0.ptr.trans a0
  have t0 : Trail r k (k+1) (localStack sp) := e0.trail.widen (by
    unfold area localStack; rw [a0,room.downNat 8 (by decide)]; omega)
  have e1 := op208511 o e0.atEnd
  have w2 : Words (M r (k+2)) (R r (k+2) 4) [R r k 5,ret] :=
    w1.survive ⟨Above.plain e1.trail.below,e1.other 4 (by decide)⟩
  have p1 := (e1.other 4 (by decide)).trans p0
  have t1 : Trail r (k+1) (k+2) (localStack sp) := e1.trail.widen (fun _ hit => False.elim hit)
  have a2 : R r (k+2) 4 - 8 = down sp 16 := by rw [p1]; exact downSub sp 8 8
  have u2 : Pushed r (k+2) root 0x208516 (R r (k+2) 4 - 8) (R r (k+2) 15) :=
    pushHi o e1.atEnd.dest rfl (by rw [a2]; exact room.push e1.atEnd.bank 16 (by decide))
      0x57 (by unfold PushOpcode; decide) bytes208514
  have e2 := pushed e1.atEnd.bank u2
  have w3 := u2.words w2
  rw [e1.other 15 (by decide),e0.other 15 (by decide)] at w3
  have p2 := e2.ptr.trans a2
  have t2 : Trail r (k+2) (k+3) (localStack sp) := e2.trail.widen (by
    unfold area localStack; rw [a2,room.downNat 16 (by decide)]; omega)
  have a3 : R r (k+3) 4 - 8 = down sp 24 := by rw [p2]; exact downSub sp 16 8
  have u3 : Pushed r (k+3) root 0x208518 (R r (k+3) 4 - 8) (R r (k+3) 14) :=
    pushHi o e2.atEnd.dest rfl (by rw [a3]; exact room.push e2.atEnd.bank 24 (by decide))
      0x56 (by unfold PushOpcode; decide) bytes208516
  have e3 := pushed e2.atEnd.bank u3
  have w4 := u3.words w3
  rw [e2.other 14 (by decide),e1.other 14 (by decide),e0.other 14 (by decide)] at w4
  have p3 := e3.ptr.trans a3
  have t3 : Trail r (k+3) (k+4) (localStack sp) := e3.trail.widen (by
    unfold area localStack; rw [a3,room.downNat 24 (by decide)]; omega)
  have a4 : R r (k+4) 4 - 8 = down sp 32 := by rw [p3]; exact downSub sp 24 8
  have u4 : Pushed r (k+4) root 0x20851a (R r (k+4) 4 - 8) (R r (k+4) 13) :=
    pushHi o e3.atEnd.dest rfl (by rw [a4]; exact room.push e3.atEnd.bank 32 (by decide))
      0x55 (by unfold PushOpcode; decide) bytes208518
  have e4 := pushed e3.atEnd.bank u4
  have w5 := u4.words w4
  rw [e3.other 13 (by decide),e2.other 13 (by decide),e1.other 13 (by decide),e0.other 13 (by decide)] at w5
  have p4 := e4.ptr.trans a4
  have t4 : Trail r (k+4) (k+5) (localStack sp) := e4.trail.widen (by
    unfold area localStack; rw [a4,room.downNat 32 (by decide)]; omega)
  have a5 : R r (k+5) 4 - 8 = down sp 40 := by rw [p4]; exact downSub sp 32 8
  have u5 : Pushed r (k+5) root 0x20851c (R r (k+5) 4 - 8) (R r (k+5) 12) :=
    pushHi o e4.atEnd.dest rfl (by rw [a5]; exact room.push e4.atEnd.bank 40 (by decide))
      0x54 (by unfold PushOpcode; decide) bytes20851a
  have e5 := pushed e4.atEnd.bank u5
  have w6 := u5.words w5
  rw [e4.other 12 (by decide),e3.other 12 (by decide),e2.other 12 (by decide),e1.other 12 (by decide),e0.other 12 (by decide)] at w6
  have p5 := e5.ptr.trans a5
  have t5 : Trail r (k+5) (k+6) (localStack sp) := e5.trail.widen (by
    unfold area localStack; rw [a5,room.downNat 40 (by decide)]; omega)
  have a6 : R r (k+6) 4 - 8 = down sp 48 := by rw [p5]; exact downSub sp 40 8
  have u6 : Pushed r (k+6) root 0x20851d (R r (k+6) 4 - 8) (R r (k+6) 3) :=
    push o e5.atEnd.dest rfl (by rw [a6]; exact room.push e5.atEnd.bank 48 (by decide))
      0x53 (by unfold PushOpcode; decide) bytes20851c
  have e6 := pushed e5.atEnd.bank u6
  have w7 := u6.words w6
  rw [e5.other 3 (by decide),e4.other 3 (by decide),e3.other 3 (by decide),e2.other 3 (by decide),e1.other 3 (by decide),e0.other 3 (by decide)] at w7
  have p6 := e6.ptr.trans a6
  have t6 : Trail r (k+6) (k+7) (localStack sp) := e6.trail.widen (by
    unfold area localStack; rw [a6,room.downNat 48 (by decide)]; omega)
  refine ⟨⟨e6.atEnd,((((((t0.trans t1).trans t2).trans t3).trans t4).trans t5).trans t6)⟩,p6,?_,?_,?_⟩
  · rw [e6.other 5 (by decide),e5.other 5 (by decide),e4.other 5 (by decide),e3.other 5 (by decide),e2.other 5 (by decide),e1.val,p0]
  · rw [e6.other 7 (by decide),e5.other 7 (by decide),e4.other 7 (by decide),e3.other 7 (by decide),e2.other 7 (by decide),e1.other 7 (by decide),e0.other 7 (by decide)]
  · rw [←p6]; exact w7

theorem pickPop (o : Ordinary r) (h : Here r k root 0x208611)
    (ptr : R r k 4 = down sp 48) (entry : Nat)
    (words : Words (M r k) (down sp 48) (pickWords r entry ret)) (low : ret.toNat < 2^32)
    :
    Walk r k (k+7) root ret noWrite ∧ R r (k+7) 4 = sp + 8 ∧
      R r (k+7) 0 = R r k 0 ∧ (∀ j, callee j → j ≠ 4 → R r (k+7) j = R r entry j) := by
  have w0 := words
  unfold pickWords at w0
  have u0 : Popped r k root 0x208612 (down sp 48) 3 (R r entry 3) :=
    pop o h.dest ptr w0.first 0x5b (by unfold PopOpcode; decide) (by decide) bytes208611
  have e0 := sameWalk h.bank u0.toNext
  have w1 := w0.shift u0.below
  have u1 : Popped r (k+1) root 0x208614 (down sp 48 + 8) 12 (R r entry 12) :=
    popHi o e0.atEnd.dest u0.ptr w1.first 0x5c (by unfold PopOpcode; decide) (by decide) bytes208612
  have e1 := sameWalk e0.atEnd.bank u1.toNext
  have w2 := w1.shift u1.below
  have u2 : Popped r (k+2) root 0x208616 (down sp 48 + 8 + 8) 13 (R r entry 13) :=
    popHi o e1.atEnd.dest u1.ptr w2.first 0x5d (by unfold PopOpcode; decide) (by decide) bytes208614
  have e2 := sameWalk e1.atEnd.bank u2.toNext
  have w3 := w2.shift u2.below
  have u3 : Popped r (k+3) root 0x208618 (down sp 48 + 8 + 8 + 8) 14 (R r entry 14) :=
    popHi o e2.atEnd.dest u2.ptr w3.first 0x5e (by unfold PopOpcode; decide) (by decide) bytes208616
  have e3 := sameWalk e2.atEnd.bank u3.toNext
  have w4 := w3.shift u3.below
  have u4 : Popped r (k+4) root 0x20861a (down sp 48 + 8 + 8 + 8 + 8) 15 (R r entry 15) :=
    popHi o e3.atEnd.dest u3.ptr w4.first 0x5f (by unfold PopOpcode; decide) (by decide) bytes208618
  have e4 := sameWalk e3.atEnd.bank u4.toNext
  have w5 := w4.shift u4.below
  have u5 : Popped r (k+5) root 0x20861b (down sp 48 + 8 + 8 + 8 + 8 + 8) 5 (R r entry 5) :=
    pop o e4.atEnd.dest u4.ptr w5.first 0x5d (by unfold PopOpcode; decide) (by decide) bytes20861a
  have e5 := sameWalk e4.atEnd.bank u5.toNext
  have w6 := w5.shift u5.below
  have e6 := returning o e5.atEnd u5.ptr w6.first low bytes20861b
  refine ⟨⟨e6.atEnd,((((((e0.trail.trans e1.trail).trans e2.trail).trans e3.trail).trans e4.trail).trans e5.trail).trans e6.trail)⟩,?_,?_,?_⟩
  · rw [e6.val]
    simp only [down,BitVec.sub_eq_add_neg,BitVec.add_assoc]
    exact congrArg (sp + ·) (by decide)
  · rw [e6.other 0 (by decide),popOther u5 0 (by decide) (by decide),popOther u4 0 (by decide) (by decide),popOther u3 0 (by decide) (by decide),popOther u2 0 (by decide) (by decide),popOther u1 0 (by decide) (by decide),popOther u0 0 (by decide) (by decide)]
  · intro j good ne
    have split : ∀ j : BitVec 5, callee j → j ≠ 4 →
        j = 3 ∨ j = 5 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 := by decide +kernel
    rcases split j good ne with rfl|rfl|rfl|rfl|rfl|rfl
    · rw [e6.other 3 (by decide),popOther u5 3 (by decide) (by decide),popOther u4 3 (by decide) (by decide),popOther u3 3 (by decide) (by decide),popOther u2 3 (by decide) (by decide),popOther u1 3 (by decide) (by decide),popValue u0]
    · rw [e6.other 5 (by decide),popValue u5]
    · rw [e6.other 12 (by decide),popOther u5 12 (by decide) (by decide),popOther u4 12 (by decide) (by decide),popOther u3 12 (by decide) (by decide),popOther u2 12 (by decide) (by decide),popValue u1]
    · rw [e6.other 13 (by decide),popOther u5 13 (by decide) (by decide),popOther u4 13 (by decide) (by decide),popOther u3 13 (by decide) (by decide),popValue u2]
    · rw [e6.other 14 (by decide),popOther u5 14 (by decide) (by decide),popOther u4 14 (by decide) (by decide),popValue u3]
    · rw [e6.other 15 (by decide),popOther u5 15 (by decide) (by decide),popValue u4]

def schedWords (r : KernelRun) (entry : Nat) (ret : Word) : List Word :=
  [R r entry 3,R r entry 12,R r entry 14,R r entry 15,R r entry 5,ret]

theorem schedPush (o : Ordinary r) (h : Here r k root 0x201f30)
    (room : Room sp 128) (ptr : R r k 4 = sp) (top : Contains (M r k) sp ret) :
    Walk r k (k+6) root 0x201f3b (localStack sp) ∧
    R r (k+6) 4 = down sp 40 ∧ R r (k+6) 5 = down sp 8 ∧
    R r (k+6) 7 = R r k 7 ∧ R r (k+6) 13 = R r k 13 ∧
    Words (M r (k+6)) (down sp 40) (schedWords r k ret) := by
  have w0 : Words (M r k) (R r k 4) [ret] := by rw [ptr]; exact ⟨top,True.intro⟩
  have bot := room.lo
  have a0 : R r k 4 - 8 = down sp 8 := by rw [ptr]; rfl
  have u0 : Pushed r k root 0x201f31 (R r k 4 - 8) (R r k 5) :=
    push o h.dest rfl (by rw [a0]; exact room.push h.bank 8 (by decide))
      0x55 (by unfold PushOpcode; decide) bytes201f30
  have e0 := pushed h.bank u0
  have w1 := u0.words w0
  have p0 := e0.ptr.trans a0
  have t0 : Trail r k (k+1) (localStack sp) := e0.trail.widen (by
    unfold area localStack; rw [a0,room.downNat 8 (by decide)]; omega)
  have e1 := op201f31 o e0.atEnd
  have w2 : Words (M r (k+2)) (R r (k+2) 4) [R r k 5,ret] :=
    w1.survive ⟨Above.plain e1.trail.below,e1.other 4 (by decide)⟩
  have p1 := (e1.other 4 (by decide)).trans p0
  have t1 : Trail r (k+1) (k+2) (localStack sp) := e1.trail.widen (fun _ hit => False.elim hit)
  have a2 : R r (k+2) 4 - 8 = down sp 16 := by rw [p1]; exact downSub sp 8 8
  have u2 : Pushed r (k+2) root 0x201f36 (R r (k+2) 4 - 8) (R r (k+2) 15) :=
    pushHi o e1.atEnd.dest rfl (by rw [a2]; exact room.push e1.atEnd.bank 16 (by decide))
      0x57 (by unfold PushOpcode; decide) bytes201f34
  have e2 := pushed e1.atEnd.bank u2
  have w3 := u2.words w2
  rw [e1.other 15 (by decide),e0.other 15 (by decide)] at w3
  have p2 := e2.ptr.trans a2
  have t2 : Trail r (k+2) (k+3) (localStack sp) := e2.trail.widen (by
    unfold area localStack; rw [a2,room.downNat 16 (by decide)]; omega)
  have a3 : R r (k+3) 4 - 8 = down sp 24 := by rw [p2]; exact downSub sp 16 8
  have u3 : Pushed r (k+3) root 0x201f38 (R r (k+3) 4 - 8) (R r (k+3) 14) :=
    pushHi o e2.atEnd.dest rfl (by rw [a3]; exact room.push e2.atEnd.bank 24 (by decide))
      0x56 (by unfold PushOpcode; decide) bytes201f36
  have e3 := pushed e2.atEnd.bank u3
  have w4 := u3.words w3
  rw [e2.other 14 (by decide),e1.other 14 (by decide),e0.other 14 (by decide)] at w4
  have p3 := e3.ptr.trans a3
  have t3 : Trail r (k+3) (k+4) (localStack sp) := e3.trail.widen (by
    unfold area localStack; rw [a3,room.downNat 24 (by decide)]; omega)
  have a4 : R r (k+4) 4 - 8 = down sp 32 := by rw [p3]; exact downSub sp 24 8
  have u4 : Pushed r (k+4) root 0x201f3a (R r (k+4) 4 - 8) (R r (k+4) 12) :=
    pushHi o e3.atEnd.dest rfl (by rw [a4]; exact room.push e3.atEnd.bank 32 (by decide))
      0x54 (by unfold PushOpcode; decide) bytes201f38
  have e4 := pushed e3.atEnd.bank u4
  have w5 := u4.words w4
  rw [e3.other 12 (by decide),e2.other 12 (by decide),e1.other 12 (by decide),e0.other 12 (by decide)] at w5
  have p4 := e4.ptr.trans a4
  have t4 : Trail r (k+4) (k+5) (localStack sp) := e4.trail.widen (by
    unfold area localStack; rw [a4,room.downNat 32 (by decide)]; omega)
  have a5 : R r (k+5) 4 - 8 = down sp 40 := by rw [p4]; exact downSub sp 32 8
  have u5 : Pushed r (k+5) root 0x201f3b (R r (k+5) 4 - 8) (R r (k+5) 3) :=
    push o e4.atEnd.dest rfl (by rw [a5]; exact room.push e4.atEnd.bank 40 (by decide))
      0x53 (by unfold PushOpcode; decide) bytes201f3a
  have e5 := pushed e4.atEnd.bank u5
  have w6 := u5.words w5
  rw [e4.other 3 (by decide),e3.other 3 (by decide),e2.other 3 (by decide),e1.other 3 (by decide),e0.other 3 (by decide)] at w6
  have p5 := e5.ptr.trans a5
  have t5 : Trail r (k+5) (k+6) (localStack sp) := e5.trail.widen (by
    unfold area localStack; rw [a5,room.downNat 40 (by decide)]; omega)
  refine ⟨⟨e5.atEnd,(((((t0.trans t1).trans t2).trans t3).trans t4).trans t5)⟩,p5,?_,?_,?_,?_⟩
  · rw [e5.other 5 (by decide),e4.other 5 (by decide),e3.other 5 (by decide),e2.other 5 (by decide),e1.val,p0]
  · rw [e5.other 7 (by decide),e4.other 7 (by decide),e3.other 7 (by decide),e2.other 7 (by decide),e1.other 7 (by decide),e0.other 7 (by decide)]
  · rw [e5.other 13 (by decide),e4.other 13 (by decide),e3.other 13 (by decide),e2.other 13 (by decide),e1.other 13 (by decide),e0.other 13 (by decide)]
  · rw [←p5]; exact w6

theorem schedPop (o : Ordinary r) (h : Here r k root 0x201ff5)
    (ptr : R r k 4 = down sp 40) (entry : Nat)
    (words : Words (M r k) (down sp 40) (schedWords r entry ret)) (low : ret.toNat < 2^32)
    (r13 : R r k 13 = R r entry 13) :
    Walk r k (k+6) root ret noWrite ∧ segs (stage r (k+6)) = segs (stage r k) ∧ R r (k+6) 4 = sp + 8 ∧
      R r (k+6) 0 = R r k 0 ∧ (∀ j, callee j → j ≠ 4 → R r (k+6) j = R r entry j) := by
  have w0 := words
  unfold schedWords at w0
  have u0 : Popped r k root 0x201ff6 (down sp 40) 3 (R r entry 3) :=
    pop o h.dest ptr w0.first 0x5b (by unfold PopOpcode; decide) (by decide) bytes201ff5
  have e0 := sameWalk h.bank u0.toNext
  have w1 := w0.shift u0.below
  have u1 : Popped r (k+1) root 0x201ff8 (down sp 40 + 8) 12 (R r entry 12) :=
    popHi o e0.atEnd.dest u0.ptr w1.first 0x5c (by unfold PopOpcode; decide) (by decide) bytes201ff6
  have e1 := sameWalk e0.atEnd.bank u1.toNext
  have w2 := w1.shift u1.below
  have u2 : Popped r (k+2) root 0x201ffa (down sp 40 + 8 + 8) 14 (R r entry 14) :=
    popHi o e1.atEnd.dest u1.ptr w2.first 0x5e (by unfold PopOpcode; decide) (by decide) bytes201ff8
  have e2 := sameWalk e1.atEnd.bank u2.toNext
  have w3 := w2.shift u2.below
  have u3 : Popped r (k+3) root 0x201ffc (down sp 40 + 8 + 8 + 8) 15 (R r entry 15) :=
    popHi o e2.atEnd.dest u2.ptr w3.first 0x5f (by unfold PopOpcode; decide) (by decide) bytes201ffa
  have e3 := sameWalk e2.atEnd.bank u3.toNext
  have w4 := w3.shift u3.below
  have u4 : Popped r (k+4) root 0x201ffd (down sp 40 + 8 + 8 + 8 + 8) 5 (R r entry 5) :=
    pop o e3.atEnd.dest u3.ptr w4.first 0x5d (by unfold PopOpcode; decide) (by decide) bytes201ffc
  have e4 := sameWalk e3.atEnd.bank u4.toNext
  have w5 := w4.shift u4.below
  have e5 := returning o e4.atEnd u4.ptr w5.first low bytes201ffd
  refine ⟨⟨e5.atEnd,(((((e0.trail.trans e1.trail).trans e2.trail).trans e3.trail).trans e4.trail).trans e5.trail)⟩,?_,?_,?_,?_⟩
  · exact congrArg (segs (α := Unit)) (e5.fixed.trans (u4.high.fixed.trans
      (u3.high.fixed.trans (u2.high.fixed.trans (u1.high.fixed.trans u0.high.fixed)))))
  · rw [e5.val]
    simp only [down,BitVec.sub_eq_add_neg,BitVec.add_assoc]
    exact congrArg (sp + ·) (by decide)
  · rw [e5.other 0 (by decide),popOther u4 0 (by decide) (by decide),popOther u3 0 (by decide) (by decide),popOther u2 0 (by decide) (by decide),popOther u1 0 (by decide) (by decide),popOther u0 0 (by decide) (by decide)]
  · intro j good ne
    have split : ∀ j : BitVec 5, callee j → j ≠ 4 →
        j = 3 ∨ j = 5 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 := by decide +kernel
    rcases split j good ne with rfl|rfl|rfl|rfl|rfl|rfl
    · rw [e5.other 3 (by decide),popOther u4 3 (by decide) (by decide),popOther u3 3 (by decide) (by decide),popOther u2 3 (by decide) (by decide),popOther u1 3 (by decide) (by decide),popValue u0]
    · rw [e5.other 5 (by decide),popValue u4]
    · rw [e5.other 12 (by decide),popOther u4 12 (by decide) (by decide),popOther u3 12 (by decide) (by decide),popOther u2 12 (by decide) (by decide),popValue u1]
    · rw [e5.other 13 (by decide),popOther u4 13 (by decide) (by decide),popOther u3 13 (by decide) (by decide),popOther u2 13 (by decide) (by decide),popOther u1 13 (by decide) (by decide),popOther u0 13 (by decide) (by decide),r13]
    · rw [e5.other 14 (by decide),popOther u4 14 (by decide) (by decide),popOther u3 14 (by decide) (by decide),popValue u2]
    · rw [e5.other 15 (by decide),popOther u4 15 (by decide) (by decide),popValue u3]

end Sched
end JobChannel.HTTPS.Agent.Low
