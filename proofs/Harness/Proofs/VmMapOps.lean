import Harness.Proofs.VmIteration
import X86Proofs.Instructions.Add.Generated.RM.Triple
import X86Proofs.Instructions.Or.Generated.Imm8.Triple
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

theorem op20542e (o : Ordinary r) (h : Here r k root 0x20542e) :
    Put r k root 0x205431 6 (R r k 6 + R r k 1) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨_,edge,e⟩ := plain h.dest 0x205431
    (add_r64_r64_effect_step 0x20542e 0x48 0xce (by decide) rfl)
    (add_r64_r64_effect_exact 0x20542e 0x48 0xce (by decide) rfl)
    h.dest.pc bytes20542e rfl rfl
  refine put h.bank (Fetched.change edge o e.writes ?_)
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.flags,.rip]; simp; exact ne) rfl

theorem op205451 (o : Ordinary r) (h : Here r k root 0x205451) :
    Put r k root 0x205454 3 (R r k 3 + R r k 1) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨_,edge,e⟩ := plain h.dest 0x205454
    (add_r64_r64_effect_step 0x205451 0x48 0xcb (by decide) rfl)
    (add_r64_r64_effect_exact 0x205451 0x48 0xcb (by decide) rfl)
    h.dest.pc bytes205451 rfl rfl
  refine put h.bank (Fetched.change edge o e.writes ?_)
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 3,.flags,.rip]; simp; exact ne) rfl

theorem op205457 (o : Ordinary r) (h : Here r k root 0x205457) :
    Put r k root 0x20545b 3 (if cc (stage r k) 4 then R r k 2 else R r k 3) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨_,edge,e⟩ := plain h.dest 0x20545b
    (cmov_r64_r64_effect_step 0x205457 4 0x48 (by decide) 0xda rfl (cc (stage r k) 4))
    (cmov_r64_r64_effect_exact 0x205457 4 0x48 (by decide) 0xda rfl (cc (stage r k) 4))
    ⟨h.dest.pc,rfl⟩ bytes205457 rfl rfl
  refine put h.bank (Fetched.change edge o e.writes ?_)
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 3,.rip]; simp; exact ne) rfl

theorem op205485 (o : Ordinary r) (h : Here r k root 0x205485) :
    Put r k root 0x205489 12 (R r k 12 ||| 0x67) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨_,edge,e⟩ := plain h.dest 0x205489
    (or_r64_imm8_effect_step 0x205485 0x49 0xcc 0x67 (by decide) rfl rfl)
    (or_r64_imm8_effect_exact 0x205485 0x49 0xcc 0x67 (by decide) rfl rfl)
    h.dest.pc bytes205485 rfl rfl
  refine put h.bank (Fetched.change edge o e.writes ?_)
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 12,.flags,.rip]; simp; exact ne) rfl

theorem mapPush (o : Ordinary r) (h : Here r k root 0x205404)
    (room : Room sp 40) (ptr : R r k 4 = sp) (top : Contains (M r k) sp ret) :
    Walk r k (k+6) root 0x20540f (localStack sp) ∧
    R r (k+6) 4 = down sp 40 ∧ R r (k+6) 5 = down sp 8 ∧
    R r (k+6) 6 = R r k 6 ∧ R r (k+6) 7 = R r k 7 ∧ R r (k+6) 13 = R r k 13 ∧
    Words (M r (k+6)) (down sp 40) (schedWords r k ret) := by
  have w0 : Words (M r k) (R r k 4) [ret] := by rw [ptr]; exact ⟨top,True.intro⟩
  have bot := room.lo
  have a0 : R r k 4 - 8 = down sp 8 := by rw [ptr]; rfl
  have u0 : Pushed r k root 0x205405 (R r k 4 - 8) (R r k 5) :=
    push o h.dest rfl (by rw [a0]; exact room.push h.bank 8 (by decide))
      0x55 (by unfold PushOpcode; decide) bytes205404
  have e0 := pushed h.bank u0
  have w1 := u0.words w0
  have p0 := e0.ptr.trans a0
  have t0 : Trail r k (k+1) (localStack sp) := e0.trail.widen (by
    unfold area localStack; rw [a0,room.downNat 8 (by decide)]; omega)
  have e1 : Put r (k+1) root 0x205408 5 (R r (k+1) 4) := put e0.atEnd.bank
    (Channel.mov64RRStep o e0.atEnd.dest 0x48 0xe5 (by decide) rfl bytes205405)
  have w2 : Words (M r (k+2)) (R r (k+2) 4) [R r k 5,ret] :=
    w1.survive ⟨Above.plain e1.trail.below,e1.other 4 (by decide)⟩
  have p1 := (e1.other 4 (by decide)).trans p0
  have t1 : Trail r (k+1) (k+2) (localStack sp) := e1.trail.widen (fun _ hit => False.elim hit)
  have a2 : R r (k+2) 4 - 8 = down sp 16 := by rw [p1]; exact downSub sp 8 8
  have u2 : Pushed r (k+2) root 0x20540a (R r (k+2) 4 - 8) (R r (k+2) 15) :=
    pushHi o e1.atEnd.dest rfl (by rw [a2]; exact room.push e1.atEnd.bank 16 (by decide))
      0x57 (by unfold PushOpcode; decide) bytes205408
  have e2 := pushed e1.atEnd.bank u2
  have w3 := u2.words w2
  rw [e1.other 15 (by decide),e0.other 15 (by decide)] at w3
  have p2 := e2.ptr.trans a2
  have t2 : Trail r (k+2) (k+3) (localStack sp) := e2.trail.widen (by
    unfold area localStack; rw [a2,room.downNat 16 (by decide)]; omega)
  have a3 : R r (k+3) 4 - 8 = down sp 24 := by rw [p2]; exact downSub sp 16 8
  have u3 : Pushed r (k+3) root 0x20540c (R r (k+3) 4 - 8) (R r (k+3) 14) :=
    pushHi o e2.atEnd.dest rfl (by rw [a3]; exact room.push e2.atEnd.bank 24 (by decide))
      0x56 (by unfold PushOpcode; decide) bytes20540a
  have e3 := pushed e2.atEnd.bank u3
  have w4 := u3.words w3
  rw [e2.other 14 (by decide),e1.other 14 (by decide),e0.other 14 (by decide)] at w4
  have p3 := e3.ptr.trans a3
  have t3 : Trail r (k+3) (k+4) (localStack sp) := e3.trail.widen (by
    unfold area localStack; rw [a3,room.downNat 24 (by decide)]; omega)
  have a4 : R r (k+4) 4 - 8 = down sp 32 := by rw [p3]; exact downSub sp 24 8
  have u4 : Pushed r (k+4) root 0x20540e (R r (k+4) 4 - 8) (R r (k+4) 12) :=
    pushHi o e3.atEnd.dest rfl (by rw [a4]; exact room.push e3.atEnd.bank 32 (by decide))
      0x54 (by unfold PushOpcode; decide) bytes20540c
  have e4 := pushed e3.atEnd.bank u4
  have w5 := u4.words w4
  rw [e3.other 12 (by decide),e2.other 12 (by decide),e1.other 12 (by decide),e0.other 12 (by decide)] at w5
  have p4 := e4.ptr.trans a4
  have t4 : Trail r (k+4) (k+5) (localStack sp) := e4.trail.widen (by
    unfold area localStack; rw [a4,room.downNat 32 (by decide)]; omega)
  have a5 : R r (k+5) 4 - 8 = down sp 40 := by rw [p4]; exact downSub sp 32 8
  have u5 : Pushed r (k+5) root 0x20540f (R r (k+5) 4 - 8) (R r (k+5) 3) :=
    push o e4.atEnd.dest rfl (by rw [a5]; exact room.push e4.atEnd.bank 40 (by decide))
      0x53 (by unfold PushOpcode; decide) bytes20540e
  have e5 := pushed e4.atEnd.bank u5
  have w6 := u5.words w5
  rw [e4.other 3 (by decide),e3.other 3 (by decide),e2.other 3 (by decide),e1.other 3 (by decide),e0.other 3 (by decide)] at w6
  have p5 := e5.ptr.trans a5
  have t5 : Trail r (k+5) (k+6) (localStack sp) := e5.trail.widen (by
    unfold area localStack; rw [a5,room.downNat 40 (by decide)]; omega)
  refine ⟨⟨e5.atEnd,(((((t0.trans t1).trans t2).trans t3).trans t4).trans t5)⟩,p5,?_,?_,?_,?_,?_⟩
  · rw [e5.other 5 (by decide),e4.other 5 (by decide),e3.other 5 (by decide),e2.other 5 (by decide),e1.val,p0]
  · rw [e5.other 6 (by decide),e4.other 6 (by decide),e3.other 6 (by decide),e2.other 6 (by decide),e1.other 6 (by decide),e0.other 6 (by decide)]
  · rw [e5.other 7 (by decide),e4.other 7 (by decide),e3.other 7 (by decide),e2.other 7 (by decide),e1.other 7 (by decide),e0.other 7 (by decide)]
  · rw [e5.other 13 (by decide),e4.other 13 (by decide),e3.other 13 (by decide),e2.other 13 (by decide),e1.other 13 (by decide),e0.other 13 (by decide)]
  · rw [←p5]; exact w6

theorem mapPop (o : Ordinary r) (h : Here r k root 0x205496)
    (ptr : R r k 4 = down sp 40) (entry : Nat)
    (words : Words (M r k) (down sp 40) (schedWords r entry ret)) (low : ret.toNat < 2^32)
    (r13 : R r k 13 = R r entry 13) :
    Walk r k (k+6) root ret noWrite ∧ segs (stage r (k+6)) = segs (stage r k) ∧ R r (k+6) 4 = sp + 8 ∧
      R r (k+6) 0 = R r k 0 ∧ (∀ j, callee j → j ≠ 4 → R r (k+6) j = R r entry j) := by
  have w0 := words
  unfold schedWords at w0
  have u0 : Popped r k root 0x205497 (down sp 40) 3 (R r entry 3) :=
    pop o h.dest ptr w0.first 0x5b (by unfold PopOpcode; decide) (by decide) bytes205496
  have e0 := sameWalk h.bank u0.toNext
  have w1 := w0.shift u0.below
  have u1 : Popped r (k+1) root 0x205499 (down sp 40 + 8) 12 (R r entry 12) :=
    popHi o e0.atEnd.dest u0.ptr w1.first 0x5c (by unfold PopOpcode; decide) (by decide) bytes205497
  have e1 := sameWalk e0.atEnd.bank u1.toNext
  have w2 := w1.shift u1.below
  have u2 : Popped r (k+2) root 0x20549b (down sp 40 + 8 + 8) 14 (R r entry 14) :=
    popHi o e1.atEnd.dest u1.ptr w2.first 0x5e (by unfold PopOpcode; decide) (by decide) bytes205499
  have e2 := sameWalk e1.atEnd.bank u2.toNext
  have w3 := w2.shift u2.below
  have u3 : Popped r (k+3) root 0x20549d (down sp 40 + 8 + 8 + 8) 15 (R r entry 15) :=
    popHi o e2.atEnd.dest u2.ptr w3.first 0x5f (by unfold PopOpcode; decide) (by decide) bytes20549b
  have e3 := sameWalk e2.atEnd.bank u3.toNext
  have w4 := w3.shift u3.below
  have u4 : Popped r (k+4) root 0x20549e (down sp 40 + 8 + 8 + 8 + 8) 5 (R r entry 5) :=
    pop o e3.atEnd.dest u3.ptr w4.first 0x5d (by unfold PopOpcode; decide) (by decide) bytes20549d
  have e4 := sameWalk e3.atEnd.bank u4.toNext
  have w5 := w4.shift u4.below
  have e5 := returning o e4.atEnd u4.ptr w5.first low bytes20549e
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

theorem pageStart (o : Ordinary r) (h : Reached r k root p) (part : Slice p [0x48,0x03,0x34,0xc5,0x20,0xd0,0x20,0x00])
    (rd : Backed (r.state k).cpu.external ((reg (stage r k) 0 <<< 3) + 0x20d020) 8) :
    Changed r k root (p+8) 6 (reg (stage r k) 6 + memLoad (r.state k).cpu.external ((reg (stage r k) 0 <<< 3) + 0x20d020) 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have rd := rd.busData
  obtain ⟨t,step,e⟩ := plain h (p+8)
    (add_r64_m64_effect_step_data p 0x48 (by decide) 6 (.abs (some 0) 3 0x20d020) (by decide) rfl rfl)
    (add_r64_m64_effect_exact_data p 0x48 (by decide) 6 (.abs (some 0) 3 0x20d020) (by decide) rfl rfl)
    ⟨h.pc,rd.limit,rd⟩ part rfl rfl
  have val : reg t 6 = (reg (stage r k) 6 + memLoad (stage r k).external ((reg (stage r k) 0 <<< 3) + 0x20d020) 64) := e.writes
  rw [Backed.load (n := 64) rd,stage_ram] at val
  refine Fetched.change step o val ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.flags,.rip]; simp; exact ne) rfl

theorem mappedLow {A : Nat → Prop} (map : Direct.Mapped r k root) (tr : Trail r k l A)
    (bound : ∀ y, A y → y < 0x1600000) : Direct.Mapped r l root := by
  letI := binding r k
  have update : Direct.Enabled root (stage r l) := by
    refine ⟨map.width,fun pa hp => ((getMemoryType_readOnly pa 0 (stage r k)).2 (stage r l) tr.ctrl.1).trans
      (map.typed pa hp),map.high.of_agree ?_⟩
    intro x hx
    rw [stage_ram,stage_ram]
    exact tr.high bound _ (.inl hx)
  exact @Direct.Enabled.mk (binding r l) root _ update.width update.typed update.high

def physAt (slot : Fin 16) (i : Nat) := c6iMetalLayout.slotBase slot + num (i*4096)

theorem physOffset (slot : Fin 16) (lt : i < 16384) :
    vaAt i + 0xffffffff00000000 + c6iMetalLayout.slotBase slot = physAt slot i := by
  have e : vaAt i + 0xffffffff00000000 = num (i*4096) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add,vaNat _ (by omega),Transfer.wordNat (by omega)]
    change (0x100000000 + 4096*i + 0xffffffff00000000) % 2^64 = _
    omega
  rw [e,BitVec.add_comm]; rfl

end VmClock
end JobChannel.HTTPS.Agent.Low
