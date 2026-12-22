import Harness.Proofs.ForkExecBytes
import Harness.Proofs.RoleAuthority
import X86Proofs.Instructions.Sub.Generated.Imm8.Triple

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
open Device X86Proofs.VM Loop
namespace Channel
open _root_.JobChannel.HTTPS.Agent.Low.Direct (Flow StackPart Protected)
open _root_.JobChannel.HTTPS.Agent.Low.Dispatch (procAddr_val)
open _root_.JobChannel.HTTPS.Agent.Pipes (small_add Stationary)
variable {root ret sp : Word} {r : KernelRun} {k l : Nat} {P : Word → Prop}
variable {m m' : Ram} {slot : Fin 16}

open ForkBytes
variable {depth entry : Nat}

private theorem reserveLocals {p : Word} (o : Ordinary r) (h : Reached r k root p)
    (imm : BitVec 8) (part : Slice p (0x48 :: 0x83 :: 0xec :: immBytes 8 imm)) :
    Changed r k root (p + 4) 4 (reg (stage r k) 4 - imm.signExtend 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨_,edge,e⟩ := plain h (p+4)
    (sub_r64_imm8_effect_step p 0x48 0xec imm (by decide) rfl rfl)
    (sub_r64_imm8_effect_exact p 0x48 0xec imm (by decide) rfl rfl)
    h.pc part rfl rfl
  exact Fetched.change edge o e.writes fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 4,.flags,.rip]; simp; exact ne) rfl

def execBase (sp : Word) := sp - 8 - 8 - 8 - 8 - 8 - 8
def execSP (sp : Word) := execBase sp - 72
def execWords (r : KernelRun) (entry : Nat) (ret : Word) := [reg (stage r entry) 3, reg (stage r entry) 12, reg (stage r entry) 13, reg (stage r entry) 14, reg (stage r entry) 15, reg (stage r entry) 5, ret]

theorem execEnter (o : Ordinary r) (h : Reached r k root 0x201980)
    (ptr : reg (stage r k) 4 = sp) (top : Contains (r.state k).cpu.external sp ret)
    (space : Space (r.state k).cpu.external sp (depth+15)) :
    Reached r (k+8) root 0x201991 ∧
    Flow r k (k+8) (StackPart sp) ∧
    reg (stage r (k+8)) 4 = execSP sp ∧
    reg (stage r (k+8)) 5 = sp - 8 ∧
    (∀ j, j ≠ 4 → j ≠ 5 → reg (stage r (k+8)) j = reg (stage r k) j) ∧
    (execBase sp).toNat ≤ sp.toNat ∧
    Space (r.state (k+8)).cpu.external (execSP sp) depth ∧
    Words (r.state (k+8)).cpu.external (execBase sp) (execWords r k ret) := by
  have st0 : Stack r k (depth+15) [ret] :=
    Stack.start (by rw [ptr]; exact space) (by rw [ptr]; exact top)
  have le0 : (reg (stage r k) 4).toNat ≤ sp.toNat := Nat.le_of_eq (congrArg BitVec.toNat ptr)
  have s0 := push o h rfl st0.free.fst 0x55 (by unfold PushOpcode; decide) b201980
  have st1 := st0.push s0
  have le1 : (reg (stage r (k+1)) 4).toNat ≤ sp.toNat := by
    rw [s0.ptr]; exact sub8_le st0.free.fst le0
  have f1 := pushFlow s0 le0
  have s1 : Changed r (k+1) root 0x201984 5 (reg (stage r (k+1)) 4) :=
    mov64RRStep o s0.dest 0x48 0xe5 (by decide) rfl b201981
  have st2 := st1.still s1.still (s1.other 4 (by decide))
  have le2 : (reg (stage r (k+2)) 4).toNat ≤ sp.toNat := by rw [s1.other 4 (by decide)]; exact le1
  have f2 := f1.trans (.plain s1.still)
  have s2 := pushHi o s1.dest rfl st2.free.fst 0x57 (by unfold PushOpcode; decide) b201984
  have st3 := st2.push s2
  have le3 : (reg (stage r (k+3)) 4).toNat ≤ sp.toNat := by
    rw [s2.ptr]; exact sub8_le st2.free.fst le2
  have f3 := f2.trans (pushFlow s2 le2)
  have s3 := pushHi o s2.dest rfl st3.free.fst 0x56 (by unfold PushOpcode; decide) b201986
  have st4 := st3.push s3
  have le4 : (reg (stage r (k+4)) 4).toNat ≤ sp.toNat := by
    rw [s3.ptr]; exact sub8_le st3.free.fst le3
  have f4 := f3.trans (pushFlow s3 le3)
  have s4 := pushHi o s3.dest rfl st4.free.fst 0x55 (by unfold PushOpcode; decide) b201988
  have st5 := st4.push s4
  have le5 : (reg (stage r (k+5)) 4).toNat ≤ sp.toNat := by
    rw [s4.ptr]; exact sub8_le st4.free.fst le4
  have f5 := f4.trans (pushFlow s4 le4)
  have s5 := pushHi o s4.dest rfl st5.free.fst 0x54 (by unfold PushOpcode; decide) b20198a
  have st6 := st5.push s5
  have le6 : (reg (stage r (k+6)) 4).toNat ≤ sp.toNat := by
    rw [s5.ptr]; exact sub8_le st5.free.fst le5
  have f6 := f5.trans (pushFlow s5 le5)
  have s6 := push o s5.dest rfl st6.free.fst 0x53 (by unfold PushOpcode; decide) b20198c
  have st7 := st6.push s6
  have le7 : (reg (stage r (k+7)) 4).toNat ≤ sp.toNat := by
    rw [s6.ptr]; exact sub8_le st6.free.fst le6
  have f7 := f6.trans (pushFlow s6 le6)
  have pos : reg (stage r (k+7)) 4 = execBase sp := by
    rw [s6.ptr, s5.ptr, s4.ptr, s3.ptr, s2.ptr, s1.other 4 (by decide), s0.ptr, ptr]; rfl
  have bound := le7
  rw [pos] at bound
  have saved : Words (r.state (k+7)).cpu.external (execBase sp) (execWords r k ret) := by
    have w := st7.words
    rw [pos] at w
    have v2 : reg (stage r (k+2)) 15 = reg (stage r k) 15 := by
      rw [s1.other 15 (by decide), s0.regs 15 (by decide)]
    have v3 : reg (stage r (k+3)) 14 = reg (stage r k) 14 := by
      rw [s2.regs 14 (by decide), s1.other 14 (by decide), s0.regs 14 (by decide)]
    have v4 : reg (stage r (k+4)) 13 = reg (stage r k) 13 := by
      rw [s3.regs 13 (by decide), s2.regs 13 (by decide), s1.other 13 (by decide), s0.regs 13 (by decide)]
    have v5 : reg (stage r (k+5)) 12 = reg (stage r k) 12 := by
      rw [s4.regs 12 (by decide), s3.regs 12 (by decide), s2.regs 12 (by decide), s1.other 12 (by decide), s0.regs 12 (by decide)]
    have v6 : reg (stage r (k+6)) 3 = reg (stage r k) 3 := by
      rw [s5.regs 3 (by decide), s4.regs 3 (by decide), s3.regs 3 (by decide), s2.regs 3 (by decide), s1.other 3 (by decide), s0.regs 3 (by decide)]
    change Words _ _ [reg (stage r (k+6)) 3, reg (stage r (k+5)) 12, reg (stage r (k+4)) 13, reg (stage r (k+3)) 14, reg (stage r (k+2)) 15, reg (stage r k) 5, ret] at w
    rw [v2, v3, v4, v5, v6] at w
    exact w
  have s7 := reserveLocals o s6.dest 72 b20198d
  have f8 := f7.trans (.plain s7.still)
  have last : reg (stage r (k+8)) 4 = execSP sp := by
    rw [s7.val, pos]; rfl
  have free := st7.free.rest.rest.rest.rest.rest.rest.rest.rest.rest
  rw [pos] at free
  have loc : execBase sp - 8 - 8 - 8 - 8 - 8 - 8 - 8 - 8 - 8 = execSP sp := by
    unfold execSP; simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]; rfl
  rw [loc] at free
  refine ⟨s7.dest, f8, last, ?_, ?_, bound,
    flowSpace (P := fun _ => False) (.plain s7.still) free, saved.above (.plain s7.still.frame)⟩
  · rw [s7.other 5 (by decide), s6.regs 5 (by decide), s5.regs 5 (by decide), s4.regs 5 (by decide), s3.regs 5 (by decide), s2.regs 5 (by decide), s1.val, s0.ptr, ptr]
  · intro j n4 n5
    rw [s7.other j n4, s6.regs j n4, s5.regs j n4, s4.regs j n4, s3.regs j n4, s2.regs j n4, s1.other j n5, s0.regs j n4]

theorem execLeave (o : Ordinary r) (h : Reached r k root 0x201ace)
    (ptr : reg (stage r k) 4 = execSP sp)
    (saved : Words (r.state k).cpu.external (execBase sp) (execWords r entry ret))
    (low : ret.toNat < 2^32) :
    Reached r (k+9) root ret ∧ reg (stage r (k+9)) 4 = sp + 8 ∧
    reg (stage r (k+9)) 0 = reg (stage r k) 15 ∧
    (∀ j, callee j → j ≠ 4 → reg (stage r (k+9)) j = reg (stage r entry) j) ∧
    Still r k (k+9) := by
  have q0 : Changed r k root 0x201ad1 0 (reg (stage r k) 15) :=
    mov64RRStep o h 0x4c 0xf8 (by decide) rfl b201ace
  have w1 := saved.above (.plain q0.still.frame)
  have q1 : Changed r (k+1) root 0x201ad5 4 (reg (stage r (k+1)) 4 + 72) :=
    add64Imm8Step o q0.dest 0x48 0xc4 72 (by decide) rfl rfl b201ad1
  have ptr2 : reg (stage r (k+2)) 4 = execBase sp := by
    rw [q1.val, ((q0.other 4 (by decide)).trans ptr), execSP, BitVec.sub_add_cancel]
  have w2 := w1.above (.plain q1.still.frame)
  have q2 := pop o q1.dest ptr2 w2.first 0x5b (by unfold PopOpcode; decide) (by decide) b201ad5
  have w3 := w2.shift q2.below
  have q3 := popHi o q2.dest q2.ptr w3.first 0x5c (by unfold PopOpcode; decide) (by decide) b201ad6
  have w4 := w3.shift q3.below
  have q4 := popHi o q3.dest q3.ptr w4.first 0x5d (by unfold PopOpcode; decide) (by decide) b201ad8
  have w5 := w4.shift q4.below
  have q5 := popHi o q4.dest q4.ptr w5.first 0x5e (by unfold PopOpcode; decide) (by decide) b201ada
  have w6 := w5.shift q5.below
  have q6 := popHi o q5.dest q5.ptr w6.first 0x5f (by unfold PopOpcode; decide) (by decide) b201adc
  have w7 := w6.shift q6.below
  have q7 := pop o q6.dest q6.ptr w7.first 0x5d (by unfold PopOpcode; decide) (by decide) b201ade
  have w8 := w7.shift q7.below
  have p : reg (stage r (k+8)) 4 = sp := by
    have := q7.ptr
    simp only [execBase, BitVec.sub_add_cancel] at this
    exact this
  have top := w8.first
  simp only [execBase, BitVec.sub_add_cancel] at top
  have last := leave o q7.dest p top low b201adf
  refine ⟨last.dest, last.val, ?_, ?_, (((((((q0.still.trans q1.still).trans q2.still).trans q3.still).trans q4.still).trans q5.still).trans q6.still).trans q7.still).trans last.still⟩
  ·
    exact (last.other 0 (by decide)).trans ((q7.regs 0 (by decide) (by decide)).trans ((q6.regs 0 (by decide) (by decide)).trans ((q5.regs 0 (by decide) (by decide)).trans ((q4.regs 0 (by decide) (by decide)).trans ((q3.regs 0 (by decide) (by decide)).trans ((q2.regs 0 (by decide) (by decide)).trans ((q1.other 0 (by decide)).trans (q0.val))))))))
  · intro j hc ne
    rw [callee_saved_mem] at hc
    rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    ·
      exact (last.other 3 (by decide)).trans ((q7.regs 3 (by decide) (by decide)).trans ((q6.regs 3 (by decide) (by decide)).trans ((q5.regs 3 (by decide) (by decide)).trans ((q4.regs 3 (by decide) (by decide)).trans ((q3.regs 3 (by decide) (by decide)).trans (q2.val))))))
    · exact False.elim (ne rfl)
    ·
      exact (last.other 5 (by decide)).trans (q7.val)
    ·
      exact (last.other 12 (by decide)).trans ((q7.regs 12 (by decide) (by decide)).trans ((q6.regs 12 (by decide) (by decide)).trans ((q5.regs 12 (by decide) (by decide)).trans ((q4.regs 12 (by decide) (by decide)).trans (q3.val)))))
    ·
      exact (last.other 13 (by decide)).trans ((q7.regs 13 (by decide) (by decide)).trans ((q6.regs 13 (by decide) (by decide)).trans ((q5.regs 13 (by decide) (by decide)).trans (q4.val))))
    ·
      exact (last.other 14 (by decide)).trans ((q7.regs 14 (by decide) (by decide)).trans ((q6.regs 14 (by decide) (by decide)).trans (q5.val)))
    ·
      exact (last.other 15 (by decide)).trans ((q7.regs 15 (by decide) (by decide)).trans (q6.val))

def forkBase (sp : Word) := sp - 8 - 8 - 8 - 8 - 8
def forkSP (sp : Word) := forkBase sp
def forkWords (r : KernelRun) (entry : Nat) (ret : Word) := [reg (stage r entry) 3, reg (stage r entry) 12, reg (stage r entry) 14, reg (stage r entry) 15, reg (stage r entry) 5, ret]

theorem forkEnter (o : Ordinary r) (h : Reached r k root 0x201414)
    (ptr : reg (stage r k) 4 = sp) (top : Contains (r.state k).cpu.external sp ret)
    (space : Space (r.state k).cpu.external sp (depth+5)) :
    Reached r (k+6) root 0x20141f ∧
    Flow r k (k+6) (StackPart sp) ∧
    reg (stage r (k+6)) 4 = forkSP sp ∧
    reg (stage r (k+6)) 5 = sp - 8 ∧
    (∀ j, j ≠ 4 → j ≠ 5 → reg (stage r (k+6)) j = reg (stage r k) j) ∧
    (forkBase sp).toNat ≤ sp.toNat ∧
    Space (r.state (k+6)).cpu.external (forkSP sp) depth ∧
    Words (r.state (k+6)).cpu.external (forkBase sp) (forkWords r k ret) := by
  have st0 : Stack r k (depth+5) [ret] :=
    Stack.start (by rw [ptr]; exact space) (by rw [ptr]; exact top)
  have le0 : (reg (stage r k) 4).toNat ≤ sp.toNat := Nat.le_of_eq (congrArg BitVec.toNat ptr)
  have s0 := push o h rfl st0.free.fst 0x55 (by unfold PushOpcode; decide) b201414
  have st1 := st0.push s0
  have le1 : (reg (stage r (k+1)) 4).toNat ≤ sp.toNat := by
    rw [s0.ptr]; exact sub8_le st0.free.fst le0
  have f1 := pushFlow s0 le0
  have s1 : Changed r (k+1) root 0x201418 5 (reg (stage r (k+1)) 4) :=
    mov64RRStep o s0.dest 0x48 0xe5 (by decide) rfl b201415
  have st2 := st1.still s1.still (s1.other 4 (by decide))
  have le2 : (reg (stage r (k+2)) 4).toNat ≤ sp.toNat := by rw [s1.other 4 (by decide)]; exact le1
  have f2 := f1.trans (.plain s1.still)
  have s2 := pushHi o s1.dest rfl st2.free.fst 0x57 (by unfold PushOpcode; decide) b201418
  have st3 := st2.push s2
  have le3 : (reg (stage r (k+3)) 4).toNat ≤ sp.toNat := by
    rw [s2.ptr]; exact sub8_le st2.free.fst le2
  have f3 := f2.trans (pushFlow s2 le2)
  have s3 := pushHi o s2.dest rfl st3.free.fst 0x56 (by unfold PushOpcode; decide) b20141a
  have st4 := st3.push s3
  have le4 : (reg (stage r (k+4)) 4).toNat ≤ sp.toNat := by
    rw [s3.ptr]; exact sub8_le st3.free.fst le3
  have f4 := f3.trans (pushFlow s3 le3)
  have s4 := pushHi o s3.dest rfl st4.free.fst 0x54 (by unfold PushOpcode; decide) b20141c
  have st5 := st4.push s4
  have le5 : (reg (stage r (k+5)) 4).toNat ≤ sp.toNat := by
    rw [s4.ptr]; exact sub8_le st4.free.fst le4
  have f5 := f4.trans (pushFlow s4 le4)
  have s5 := push o s4.dest rfl st5.free.fst 0x53 (by unfold PushOpcode; decide) b20141e
  have st6 := st5.push s5
  have le6 : (reg (stage r (k+6)) 4).toNat ≤ sp.toNat := by
    rw [s5.ptr]; exact sub8_le st5.free.fst le5
  have f6 := f5.trans (pushFlow s5 le5)
  have pos : reg (stage r (k+6)) 4 = forkBase sp := by
    rw [s5.ptr, s4.ptr, s3.ptr, s2.ptr, s1.other 4 (by decide), s0.ptr, ptr]; rfl
  have bound := le6
  rw [pos] at bound
  have saved : Words (r.state (k+6)).cpu.external (forkBase sp) (forkWords r k ret) := by
    have w := st6.words
    rw [pos] at w
    have v2 : reg (stage r (k+2)) 15 = reg (stage r k) 15 := by
      rw [s1.other 15 (by decide), s0.regs 15 (by decide)]
    have v3 : reg (stage r (k+3)) 14 = reg (stage r k) 14 := by
      rw [s2.regs 14 (by decide), s1.other 14 (by decide), s0.regs 14 (by decide)]
    have v4 : reg (stage r (k+4)) 12 = reg (stage r k) 12 := by
      rw [s3.regs 12 (by decide), s2.regs 12 (by decide), s1.other 12 (by decide), s0.regs 12 (by decide)]
    have v5 : reg (stage r (k+5)) 3 = reg (stage r k) 3 := by
      rw [s4.regs 3 (by decide), s3.regs 3 (by decide), s2.regs 3 (by decide), s1.other 3 (by decide), s0.regs 3 (by decide)]
    change Words _ _ [reg (stage r (k+5)) 3, reg (stage r (k+4)) 12, reg (stage r (k+3)) 14, reg (stage r (k+2)) 15, reg (stage r k) 5, ret] at w
    rw [v2, v3, v4, v5] at w
    exact w
  have free := st6.free
  rw [pos] at free
  refine ⟨s5.dest, f6, pos, ?_, ?_, bound, free, saved⟩
  · rw [s5.regs 5 (by decide), s4.regs 5 (by decide), s3.regs 5 (by decide), s2.regs 5 (by decide), s1.val, s0.ptr, ptr]
  · intro j n4 n5
    rw [s5.regs j n4, s4.regs j n4, s3.regs j n4, s2.regs j n4, s1.other j n5, s0.regs j n4]

theorem forkLeave (o : Ordinary r) (h : Reached r k root 0x2015cb)
    (ptr : reg (stage r k) 4 = forkSP sp)
    (saved : Words (r.state k).cpu.external (forkBase sp) (forkWords r entry ret))
    (low : ret.toNat < 2^32)
    (r13 : reg (stage r k) 13 = reg (stage r entry) 13) :
    Reached r (k+6) root ret ∧ reg (stage r (k+6)) 4 = sp + 8 ∧
    reg (stage r (k+6)) 0 = reg (stage r k) 0 ∧
    (∀ j, callee j → j ≠ 4 → reg (stage r (k+6)) j = reg (stage r entry) j) ∧
    Still r k (k+6) := by
  have q0 := pop o h ptr saved.first 0x5b (by unfold PopOpcode; decide) (by decide) b2015cb
  have w1 := saved.shift q0.below
  have q1 := popHi o q0.dest q0.ptr w1.first 0x5c (by unfold PopOpcode; decide) (by decide) b2015cc
  have w2 := w1.shift q1.below
  have q2 := popHi o q1.dest q1.ptr w2.first 0x5e (by unfold PopOpcode; decide) (by decide) b2015ce
  have w3 := w2.shift q2.below
  have q3 := popHi o q2.dest q2.ptr w3.first 0x5f (by unfold PopOpcode; decide) (by decide) b2015d0
  have w4 := w3.shift q3.below
  have q4 := pop o q3.dest q3.ptr w4.first 0x5d (by unfold PopOpcode; decide) (by decide) b2015d2
  have w5 := w4.shift q4.below
  have p : reg (stage r (k+5)) 4 = sp := by
    have := q4.ptr
    simp only [forkSP, forkBase, BitVec.sub_add_cancel] at this
    exact this
  have top := w5.first
  simp only [forkBase, BitVec.sub_add_cancel] at top
  have last := leave o q4.dest p top low b2015d3
  refine ⟨last.dest, last.val, ?_, ?_, ((((q0.still.trans q1.still).trans q2.still).trans q3.still).trans q4.still).trans last.still⟩
  ·
    exact (last.other 0 (by decide)).trans ((q4.regs 0 (by decide) (by decide)).trans ((q3.regs 0 (by decide) (by decide)).trans ((q2.regs 0 (by decide) (by decide)).trans ((q1.regs 0 (by decide) (by decide)).trans ((q0.regs 0 (by decide) (by decide)).trans (rfl))))))
  · intro j hc ne
    rw [callee_saved_mem] at hc
    rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    ·
      exact (last.other 3 (by decide)).trans ((q4.regs 3 (by decide) (by decide)).trans ((q3.regs 3 (by decide) (by decide)).trans ((q2.regs 3 (by decide) (by decide)).trans ((q1.regs 3 (by decide) (by decide)).trans (q0.val)))))
    · exact False.elim (ne rfl)
    ·
      exact (last.other 5 (by decide)).trans (q4.val)
    ·
      exact (last.other 12 (by decide)).trans ((q4.regs 12 (by decide) (by decide)).trans ((q3.regs 12 (by decide) (by decide)).trans ((q2.regs 12 (by decide) (by decide)).trans (q1.val))))
    ·
      exact (last.other 13 (by decide)).trans ((q4.regs 13 (by decide) (by decide)).trans ((q3.regs 13 (by decide) (by decide)).trans ((q2.regs 13 (by decide) (by decide)).trans ((q1.regs 13 (by decide) (by decide)).trans ((q0.regs 13 (by decide) (by decide)).trans (r13))))))
    ·
      exact (last.other 14 (by decide)).trans ((q4.regs 14 (by decide) (by decide)).trans ((q3.regs 14 (by decide) (by decide)).trans (q2.val)))
    ·
      exact (last.other 15 (by decide)).trans ((q4.regs 15 (by decide) (by decide)).trans (q3.val))

def copyImageBase (sp : Word) := sp - 8 - 8 - 8 - 8 - 8
def copyImageSP (sp : Word) := copyImageBase sp
def copyImageWords (r : KernelRun) (entry : Nat) (ret : Word) := [reg (stage r entry) 0, reg (stage r entry) 3, reg (stage r entry) 14, reg (stage r entry) 15, reg (stage r entry) 5, ret]

theorem copyImageEnter (o : Ordinary r) (h : Reached r k root 0x205760)
    (ptr : reg (stage r k) 4 = sp) (top : Contains (r.state k).cpu.external sp ret)
    (space : Space (r.state k).cpu.external sp (depth+5)) :
    Reached r (k+6) root 0x20576a ∧
    Flow r k (k+6) (StackPart sp) ∧
    reg (stage r (k+6)) 4 = copyImageSP sp ∧
    reg (stage r (k+6)) 5 = sp - 8 ∧
    (∀ j, j ≠ 4 → j ≠ 5 → reg (stage r (k+6)) j = reg (stage r k) j) ∧
    (copyImageBase sp).toNat ≤ sp.toNat ∧
    Space (r.state (k+6)).cpu.external (copyImageSP sp) depth ∧
    Words (r.state (k+6)).cpu.external (copyImageBase sp) (copyImageWords r k ret) := by
  have st0 : Stack r k (depth+5) [ret] :=
    Stack.start (by rw [ptr]; exact space) (by rw [ptr]; exact top)
  have le0 : (reg (stage r k) 4).toNat ≤ sp.toNat := Nat.le_of_eq (congrArg BitVec.toNat ptr)
  have s0 := push o h rfl st0.free.fst 0x55 (by unfold PushOpcode; decide) b205760
  have st1 := st0.push s0
  have le1 : (reg (stage r (k+1)) 4).toNat ≤ sp.toNat := by
    rw [s0.ptr]; exact sub8_le st0.free.fst le0
  have f1 := pushFlow s0 le0
  have s1 : Changed r (k+1) root 0x205764 5 (reg (stage r (k+1)) 4) :=
    mov64RRStep o s0.dest 0x48 0xe5 (by decide) rfl b205761
  have st2 := st1.still s1.still (s1.other 4 (by decide))
  have le2 : (reg (stage r (k+2)) 4).toNat ≤ sp.toNat := by rw [s1.other 4 (by decide)]; exact le1
  have f2 := f1.trans (.plain s1.still)
  have s2 := pushHi o s1.dest rfl st2.free.fst 0x57 (by unfold PushOpcode; decide) b205764
  have st3 := st2.push s2
  have le3 : (reg (stage r (k+3)) 4).toNat ≤ sp.toNat := by
    rw [s2.ptr]; exact sub8_le st2.free.fst le2
  have f3 := f2.trans (pushFlow s2 le2)
  have s3 := pushHi o s2.dest rfl st3.free.fst 0x56 (by unfold PushOpcode; decide) b205766
  have st4 := st3.push s3
  have le4 : (reg (stage r (k+4)) 4).toNat ≤ sp.toNat := by
    rw [s3.ptr]; exact sub8_le st3.free.fst le3
  have f4 := f3.trans (pushFlow s3 le3)
  have s4 := push o s3.dest rfl st4.free.fst 0x53 (by unfold PushOpcode; decide) b205768
  have st5 := st4.push s4
  have le5 : (reg (stage r (k+5)) 4).toNat ≤ sp.toNat := by
    rw [s4.ptr]; exact sub8_le st4.free.fst le4
  have f5 := f4.trans (pushFlow s4 le4)
  have s5 := push o s4.dest rfl st5.free.fst 0x50 (by unfold PushOpcode; decide) b205769
  have st6 := st5.push s5
  have le6 : (reg (stage r (k+6)) 4).toNat ≤ sp.toNat := by
    rw [s5.ptr]; exact sub8_le st5.free.fst le5
  have f6 := f5.trans (pushFlow s5 le5)
  have pos : reg (stage r (k+6)) 4 = copyImageBase sp := by
    rw [s5.ptr, s4.ptr, s3.ptr, s2.ptr, s1.other 4 (by decide), s0.ptr, ptr]; rfl
  have bound := le6
  rw [pos] at bound
  have saved : Words (r.state (k+6)).cpu.external (copyImageBase sp) (copyImageWords r k ret) := by
    have w := st6.words
    rw [pos] at w
    have v2 : reg (stage r (k+2)) 15 = reg (stage r k) 15 := by
      rw [s1.other 15 (by decide), s0.regs 15 (by decide)]
    have v3 : reg (stage r (k+3)) 14 = reg (stage r k) 14 := by
      rw [s2.regs 14 (by decide), s1.other 14 (by decide), s0.regs 14 (by decide)]
    have v4 : reg (stage r (k+4)) 3 = reg (stage r k) 3 := by
      rw [s3.regs 3 (by decide), s2.regs 3 (by decide), s1.other 3 (by decide), s0.regs 3 (by decide)]
    have v5 : reg (stage r (k+5)) 0 = reg (stage r k) 0 := by
      rw [s4.regs 0 (by decide), s3.regs 0 (by decide), s2.regs 0 (by decide), s1.other 0 (by decide), s0.regs 0 (by decide)]
    change Words _ _ [reg (stage r (k+5)) 0, reg (stage r (k+4)) 3, reg (stage r (k+3)) 14, reg (stage r (k+2)) 15, reg (stage r k) 5, ret] at w
    rw [v2, v3, v4, v5] at w
    exact w
  have free := st6.free
  rw [pos] at free
  refine ⟨s5.dest, f6, pos, ?_, ?_, bound, free, saved⟩
  · rw [s5.regs 5 (by decide), s4.regs 5 (by decide), s3.regs 5 (by decide), s2.regs 5 (by decide), s1.val, s0.ptr, ptr]
  · intro j n4 n5
    rw [s5.regs j n4, s4.regs j n4, s3.regs j n4, s2.regs j n4, s1.other j n5, s0.regs j n4]

theorem copyImageLeave (o : Ordinary r) (h : Reached r k root 0x2057d9)
    (ptr : reg (stage r k) 4 = copyImageSP sp)
    (saved : Words (r.state k).cpu.external (copyImageBase sp) (copyImageWords r entry ret))
    (low : ret.toNat < 2^32)
    (keep : ∀ j, j = 12 ∨ j = 13 → reg (stage r k) j = reg (stage r entry) j) :
    Reached r (k+7) root ret ∧ reg (stage r (k+7)) 4 = sp + 8 ∧
    reg (stage r (k+7)) 0 = reg (stage r k) 3 ∧
    (∀ j, callee j → j ≠ 4 → reg (stage r (k+7)) j = reg (stage r entry) j) ∧
    Still r k (k+7) := by
  have start : Changed r k root 0x2057dc 0 (reg (stage r k) 3) :=
    mov64RRStep o h 0x48 0xd8 (by decide) rfl b2057d9
  have q0 : Changed r (k+1) root 0x2057e0 4 (reg (stage r (k+1)) 4 + 8) :=
    add64Imm8Step o start.dest 0x48 0xc4 8 (by decide) rfl rfl b2057dc
  have ptr1 : reg (stage r (k+2)) 4 = copyImageBase sp + 8 := by
    rw [q0.val,start.other 4 (by decide),ptr]; rfl
  have st := start.still.trans q0.still
  have w1 := saved.rest.above (.plain st.frame)
  have q1 := pop o q0.dest ptr1 w1.first 0x5b (by unfold PopOpcode; decide) (by decide) b2057e0
  have w2 := w1.shift q1.below
  have q2 := popHi o q1.dest q1.ptr w2.first 0x5e (by unfold PopOpcode; decide) (by decide) b2057e1
  have w3 := w2.shift q2.below
  have q3 := popHi o q2.dest q2.ptr w3.first 0x5f (by unfold PopOpcode; decide) (by decide) b2057e3
  have w4 := w3.shift q3.below
  have q4 := pop o q3.dest q3.ptr w4.first 0x5d (by unfold PopOpcode; decide) (by decide) b2057e5
  have w5 := w4.shift q4.below
  have p : reg (stage r (k+6)) 4 = sp := by
    have := q4.ptr
    simp only [copyImageBase, BitVec.sub_add_cancel] at this
    exact this
  have top := w5.first
  simp only [copyImageBase, BitVec.sub_add_cancel] at top
  have last := leave o q4.dest p top low b2057e6
  refine ⟨last.dest,last.val,?_,?_,((((st.trans q1.still).trans q2.still).trans q3.still).trans q4.still).trans last.still⟩
  · rw [last.other 0 (by decide), q4.regs 0 (by decide) (by decide), q3.regs 0 (by decide) (by decide), q2.regs 0 (by decide) (by decide), q1.regs 0 (by decide) (by decide), q0.other 0 (by decide), start.val]
  · intro j hc ne
    rw [callee_saved_mem] at hc
    rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · rw [last.other 3 (by decide), q4.regs 3 (by decide) (by decide), q3.regs 3 (by decide) (by decide), q2.regs 3 (by decide) (by decide)]
      exact q1.val
    · exact False.elim (ne rfl)
    · rw [last.other 5 (by decide)]
      exact q4.val
    · rw [last.other 12 (by decide), q4.regs 12 (by decide) (by decide), q3.regs 12 (by decide) (by decide), q2.regs 12 (by decide) (by decide), q1.regs 12 (by decide) (by decide), q0.other 12 (by decide), start.other 12 (by decide), keep 12 (by decide)]
    · rw [last.other 13 (by decide), q4.regs 13 (by decide) (by decide), q3.regs 13 (by decide) (by decide), q2.regs 13 (by decide) (by decide), q1.regs 13 (by decide) (by decide), q0.other 13 (by decide), start.other 13 (by decide), keep 13 (by decide)]
    · rw [last.other 14 (by decide), q4.regs 14 (by decide) (by decide), q3.regs 14 (by decide) (by decide)]
      exact q2.val
    · rw [last.other 15 (by decide), q4.regs 15 (by decide) (by decide)]
      exact q3.val

end Channel
end JobChannel.HTTPS.Agent.Low
