import Harness.Proofs.VmAnonEntry
import Harness.Proofs.HugeOps
import Harness.Proofs.HugeMath

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.Low
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax
open X86.Machine.Bindings.PhysicalAccess
open Harness.Spec.Runtime Kernel.Spec.PinnedKernel Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
open Device Pipes Loop Sched SchedVendor X86Proofs.VM
variable {r : KernelRun} {k l n i : Nat} {p q sp ret root w a : Word} {slot : Fin 16}

namespace VmClock

def munWords (r : KernelRun) (k : Nat) (ret : Word) :=
  [R r k 3, R r k 14, R r k 15, R r k 5, ret]

theorem munOpen (o : Ordinary r) (h : Here r k root 0x20ba90)
    (room : Room sp 40) (ptr : R r k 4 = sp) (top : Contains (M r k) sp ret) :
    Walk r k (k+6) root 0x20ba9a (localStack sp) ∧
    R r (k+6) 4 = down sp 40 ∧
    (∀ j, j ≠ 4 → j ≠ 5 → R r (k+6) j = R r k j) ∧
    Words (M r (k+6)) (down sp 32) (munWords r k ret) := by
  have w0 : Words (M r k) (R r k 4) [ret] := by rw [ptr]; exact ⟨top,True.intro⟩
  have bot := room.lo
  have a0 : R r k 4 - 8 = down sp 8 := by rw [ptr]; rfl
  have u0 : Pushed r k root 0x20ba91 (R r k 4 - 8) (R r k 5) :=
    push o h.dest rfl (by rw [a0]; exact room.push h.bank 8 (by decide))
      0x55 (by unfold PushOpcode; decide) bytes20ba90
  have e0 := pushed h.bank u0
  have w1 := u0.words w0
  have p0 := e0.ptr.trans a0
  have t0 : Trail r k (k+1) (localStack sp) := e0.trail.widen (by
    unfold area localStack; rw [a0,room.downNat 8 (by decide)]; omega)
  have e1 : Put r (k+1) root 0x20ba94 5 (R r (k+1) 4) :=
    put e0.atEnd.bank (Channel.mov64RRStep o e0.atEnd.dest 0x48 0xe5 (by decide) rfl bytes20ba91)
  have w2 : Words (M r (k+2)) (R r (k+2) 4) [R r k 5,ret] :=
    w1.survive ⟨Above.plain e1.trail.below,e1.other 4 (by decide)⟩
  have p1 := (e1.other 4 (by decide)).trans p0
  have t1 : Trail r (k+1) (k+2) (localStack sp) := e1.trail.widen (fun _ hit => False.elim hit)
  have a2 : R r (k+2) 4 - 8 = down sp 16 := by rw [p1]; exact downSub sp 8 8
  have u2 : Pushed r (k+2) root 0x20ba96 (R r (k+2) 4 - 8) (R r (k+2) 15) :=
    pushHi o e1.atEnd.dest rfl (by rw [a2]; exact room.push e1.atEnd.bank 16 (by decide))
      0x57 (by unfold PushOpcode; decide) bytes20ba94
  have e2 := pushed e1.atEnd.bank u2
  have w3 := u2.words w2
  rw [e1.other 15 (by decide),e0.other 15 (by decide)] at w3
  have p2 := e2.ptr.trans a2
  have t2 : Trail r (k+2) (k+3) (localStack sp) := e2.trail.widen (by
    unfold area localStack; rw [a2,room.downNat 16 (by decide)]; omega)
  have a3 : R r (k+3) 4 - 8 = down sp 24 := by rw [p2]; exact downSub sp 16 8
  have u3 : Pushed r (k+3) root 0x20ba98 (R r (k+3) 4 - 8) (R r (k+3) 14) :=
    pushHi o e2.atEnd.dest rfl (by rw [a3]; exact room.push e2.atEnd.bank 24 (by decide))
      0x56 (by unfold PushOpcode; decide) bytes20ba96
  have e3 := pushed e2.atEnd.bank u3
  have w4 := u3.words w3
  rw [e2.other 14 (by decide),e1.other 14 (by decide),e0.other 14 (by decide)] at w4
  have p3 := e3.ptr.trans a3
  have t3 : Trail r (k+3) (k+4) (localStack sp) := e3.trail.widen (by
    unfold area localStack; rw [a3,room.downNat 24 (by decide)]; omega)
  have a4 : R r (k+4) 4 - 8 = down sp 32 := by rw [p3]; exact downSub sp 24 8
  have u4 : Pushed r (k+4) root 0x20ba99 (R r (k+4) 4 - 8) (R r (k+4) 3) :=
    push o e3.atEnd.dest rfl (by rw [a4]; exact room.push e3.atEnd.bank 32 (by decide))
      0x53 (by unfold PushOpcode; decide) bytes20ba98
  have e4 := pushed e3.atEnd.bank u4
  have w5 := u4.words w4
  have p4 := e4.ptr.trans a4
  have t4 : Trail r (k+4) (k+5) (localStack sp) := e4.trail.widen (by
    unfold area localStack; rw [a4,room.downNat 32 (by decide)]; omega)
  rw [e3.other 3 (by decide),e2.other 3 (by decide),e1.other 3 (by decide),e0.other 3 (by decide)] at w5
  have a5 : R r (k+5) 4 - 8 = down sp 40 := by rw [p4]; exact downSub sp 32 8
  have u5 : Pushed r (k+5) root 0x20ba9a (R r (k+5) 4 - 8) (R r (k+5) 0) :=
    push o e4.atEnd.dest rfl (by rw [a5]; exact room.push e4.atEnd.bank 40 (by decide))
      0x50 (by unfold PushOpcode; decide) bytes20ba99
  have e5 := pushed e4.atEnd.bank u5
  have w6 := u5.words w5
  have p5 := e5.ptr.trans a5
  have t5 : Trail r (k+5) (k+6) (localStack sp) := e5.trail.widen (by
    unfold area localStack; rw [a5,room.downNat 40 (by decide)]; omega)
  refine ⟨⟨e5.atEnd,((((t0.trans t1).trans t2).trans t3).trans t4).trans t5⟩,p5,?_,?_⟩
  · intro j x y
    rw [e5.other j x,e4.other j x,e3.other j x,e2.other j x,e1.other j y,e0.other j x]
  · have pos : R r (k+6) 4 + 8 = down sp 32 := by
      rw [p5,←show down sp 32 - 8 = down sp 40 from downSub sp 32 8]
      exact BitVec.sub_add_cancel _ _
    rw [←pos]
    exact w6.rest

theorem munFinish (o : Ordinary r) (h : Here r l root 0x20bb31)
    (ptr : R r l 4 = down sp 40) (words : Words (M r l) (down sp 32) (munWords r k ret))
    (low : ret.toNat < 2^32) :
    Walk r l (l+6) root ret noWrite ∧ R r (l+6) 4 = sp + 8 ∧
    R r (l+6) 0 = R r l 0 ∧ R r (l+6) 5 = R r k 5 ∧
    R r (l+6) 3 = R r k 3 ∧ R r (l+6) 14 = R r k 14 ∧ R r (l+6) 15 = R r k 15 := by
  have a : Put r l root 0x20bb35 4 (R r l 4 + 8) := put h.bank
    (Channel.add64Imm8Step o h.dest 0x48 0xc4 8 (by decide) rfl rfl bytes20bb31)
  have ps : R r (l+1) 4 = down sp 32 := by
    rw [a.val,ptr,←show down sp 32 - 8 = down sp 40 from downSub sp 32 8]
    exact BitVec.sub_add_cancel _ _
  have w0 := words.above (Above.plain a.trail.below)
  unfold munWords at w0
  have u0 : Popped r (l+1) root 0x20bb36 (down sp 32) 3 (R r k 3) :=
    pop o a.atEnd.dest ps w0.first 0x5b (by unfold PopOpcode; decide) (by decide) bytes20bb35
  have e0 := sameWalk a.atEnd.bank u0.toNext
  have w1 := w0.shift u0.below
  have u1 : Popped r (l+2) root 0x20bb38 (down sp 32 + 8) 14 (R r k 14) :=
    popHi o e0.atEnd.dest u0.ptr w1.first 0x5e (by unfold PopOpcode; decide) (by decide) bytes20bb36
  have e1 := sameWalk e0.atEnd.bank u1.toNext
  have w2 := w1.shift u1.below
  have u2 : Popped r (l+3) root 0x20bb3a (down sp 32 + 8 + 8) 15 (R r k 15) :=
    popHi o e1.atEnd.dest u1.ptr w2.first 0x5f (by unfold PopOpcode; decide) (by decide) bytes20bb38
  have e2 := sameWalk e1.atEnd.bank u2.toNext
  have w3 := w2.shift u2.below
  have u3 : Popped r (l+4) root 0x20bb3b (down sp 32 + 8 + 8 + 8) 5 (R r k 5) :=
    pop o e2.atEnd.dest u2.ptr w3.first 0x5d (by unfold PopOpcode; decide) (by decide) bytes20bb3a
  have e3 := sameWalk e2.atEnd.bank u3.toNext
  have w4 := w3.shift u3.below
  have e4 := returning o e3.atEnd u3.ptr w4.first low bytes20bb3b
  refine ⟨⟨e4.atEnd,((((a.trail.trans e0.trail).trans e1.trail).trans e2.trail).trans e3.trail).trans e4.trail⟩,
    ?_,?_,?_,?_,?_,?_⟩
  · rw [e4.val]
    simp only [down,BitVec.sub_eq_add_neg,BitVec.add_assoc]
    exact congrArg (sp + ·) (by decide)
  · rw [e4.other 0 (by decide),
      popOther u3 0 (by decide) (by decide),
      popOther u2 0 (by decide) (by decide),
      popOther u1 0 (by decide) (by decide),
      popOther u0 0 (by decide) (by decide),
      a.other 0 (by decide)]
  · rw [e4.other 5 (by decide),
      popValue u3]
  · rw [e4.other 3 (by decide),
      popOther u3 3 (by decide) (by decide),
      popOther u2 3 (by decide) (by decide),
      popOther u1 3 (by decide) (by decide),
      popValue u0]
  · rw [e4.other 14 (by decide),
      popOther u3 14 (by decide) (by decide),
      popOther u2 14 (by decide) (by decide),
      popValue u1]
  · rw [e4.other 15 (by decide),
      popOther u3 15 (by decide) (by decide),
      popValue u2]

end VmClock
end JobChannel.HTTPS.Agent.Low
