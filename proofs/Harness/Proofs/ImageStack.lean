import Harness.Proofs.ImageLoop
import X86Proofs.Instructions.Sub.Generated.Imm8.Triple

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
open ForkBytes Dispatch
open Sched (M R)
variable {a b p q x y : Word} {i j n u : Nat} {src dst : Fin 16}

variable {entry : Nat}

private theorem reserveImage {p : Word} (o : Ordinary r) (h : Reached r k root p)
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

def workerSP (sp : Word) := execBase sp - 40
theorem workerEnter (o : Ordinary r) (h : Reached r k root 0x20bb72)
    (ptr : reg (stage r k) 4 = sp) (top : Contains (r.state k).cpu.external sp ret)
    (space : Space (r.state k).cpu.external sp 13) :
    Reached r (k+8) root 0x20bb83 ∧
    Flow r k (k+8) (StackPart sp) ∧
    reg (stage r (k+8)) 4 = workerSP sp ∧
    reg (stage r (k+8)) 5 = sp - 8 ∧
    (∀ j, j ≠ 4 → j ≠ 5 → reg (stage r (k+8)) j = reg (stage r k) j) ∧
    (execBase sp).toNat ≤ sp.toNat ∧
    Space (r.state (k+8)).cpu.external (execBase sp) 7 ∧
    Words (r.state (k+8)).cpu.external (execBase sp) (execWords r k ret) := by
  have st0 : Stack r k 13 [ret] :=
    Stack.start (by rw [ptr]; exact space) (by rw [ptr]; exact top)
  have le0 : (reg (stage r k) 4).toNat ≤ sp.toNat := Nat.le_of_eq (congrArg BitVec.toNat ptr)
  have s0 := push o h rfl st0.free.fst 0x55 (by unfold PushOpcode; decide) b20bb72
  have st1 := st0.push s0
  have le1 : (reg (stage r (k+1)) 4).toNat ≤ sp.toNat := by
    rw [s0.ptr]; exact sub8_le st0.free.fst le0
  have f1 := pushFlow s0 le0
  have s1 : Changed r (k+1) root 0x20bb76 5 (reg (stage r (k+1)) 4) :=
    mov64RRStep o s0.dest 0x48 0xe5 (by decide) rfl b20bb73
  have st2 := st1.still s1.still (s1.other 4 (by decide))
  have le2 : (reg (stage r (k+2)) 4).toNat ≤ sp.toNat := by rw [s1.other 4 (by decide)]; exact le1
  have f2 := f1.trans (.plain s1.still)
  have s2 := pushHi o s1.dest rfl st2.free.fst 0x57 (by unfold PushOpcode; decide) b20bb76
  have st3 := st2.push s2
  have le3 : (reg (stage r (k+3)) 4).toNat ≤ sp.toNat := by
    rw [s2.ptr]; exact sub8_le st2.free.fst le2
  have f3 := f2.trans (pushFlow s2 le2)
  have s3 := pushHi o s2.dest rfl st3.free.fst 0x56 (by unfold PushOpcode; decide) b20bb78
  have st4 := st3.push s3
  have le4 : (reg (stage r (k+4)) 4).toNat ≤ sp.toNat := by
    rw [s3.ptr]; exact sub8_le st3.free.fst le3
  have f4 := f3.trans (pushFlow s3 le3)
  have s4 := pushHi o s3.dest rfl st4.free.fst 0x55 (by unfold PushOpcode; decide) b20bb7a
  have st5 := st4.push s4
  have le5 : (reg (stage r (k+5)) 4).toNat ≤ sp.toNat := by
    rw [s4.ptr]; exact sub8_le st4.free.fst le4
  have f5 := f4.trans (pushFlow s4 le4)
  have s5 := pushHi o s4.dest rfl st5.free.fst 0x54 (by unfold PushOpcode; decide) b20bb7c
  have st6 := st5.push s5
  have le6 : (reg (stage r (k+6)) 4).toNat ≤ sp.toNat := by
    rw [s5.ptr]; exact sub8_le st5.free.fst le5
  have f6 := f5.trans (pushFlow s5 le5)
  have s6 := push o s5.dest rfl st6.free.fst 0x53 (by unfold PushOpcode; decide) b20bb7e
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
  have s7 := reserveImage o s6.dest 40 b20bb7f
  have f8 := f7.trans (.plain s7.still)
  have last : reg (stage r (k+8)) 4 = workerSP sp := by
    rw [s7.val, pos]; rfl
  have free := st7.free
  rw [pos] at free
  refine ⟨s7.dest, f8, last, ?_, ?_, bound,
    flowSpace (P := fun _ => False) (.plain s7.still) free, saved.above (.plain s7.still.frame)⟩
  · rw [s7.other 5 (by decide), s6.regs 5 (by decide), s5.regs 5 (by decide), s4.regs 5 (by decide), s3.regs 5 (by decide), s2.regs 5 (by decide), s1.val, s0.ptr, ptr]
  · intro j n4 n5
    rw [s7.other j n4, s6.regs j n4, s5.regs j n4, s4.regs j n4, s3.regs j n4, s2.regs j n4, s1.other j n5, s0.regs j n4]

theorem workerLeave (o : Ordinary r) (h : Reached r k root 0x20bd88)
    (ptr : reg (stage r k) 4 = workerSP sp)
    (saved : Words (r.state k).cpu.external (execBase sp) (execWords r entry ret))
    (low : ret.toNat < 2^32) :
    Reached r (k+8) root ret ∧ reg (stage r (k+8)) 4 = sp + 8 ∧
    reg (stage r (k+8)) 0 = reg (stage r k) 0 ∧
    (∀ j, callee j → j ≠ 4 → reg (stage r (k+8)) j = reg (stage r entry) j) ∧
    Still r k (k+8) := by
  have w1 := saved
  have q1 : Changed r k root 0x20bd8c 4 (reg (stage r k) 4 + 40) :=
    add64Imm8Step o h 0x48 0xc4 40 (by decide) rfl rfl b20bd88
  have ptr2 : reg (stage r (k+1)) 4 = execBase sp := by
    rw [q1.val, ptr, workerSP, BitVec.sub_add_cancel]
  have w2 := w1.above (.plain q1.still.frame)
  have q2 := pop o q1.dest ptr2 w2.first 0x5b (by unfold PopOpcode; decide) (by decide) b20bd8c
  have w3 := w2.shift q2.below
  have q3 := popHi o q2.dest q2.ptr w3.first 0x5c (by unfold PopOpcode; decide) (by decide) b20bd8d
  have w4 := w3.shift q3.below
  have q4 := popHi o q3.dest q3.ptr w4.first 0x5d (by unfold PopOpcode; decide) (by decide) b20bd8f
  have w5 := w4.shift q4.below
  have q5 := popHi o q4.dest q4.ptr w5.first 0x5e (by unfold PopOpcode; decide) (by decide) b20bd91
  have w6 := w5.shift q5.below
  have q6 := popHi o q5.dest q5.ptr w6.first 0x5f (by unfold PopOpcode; decide) (by decide) b20bd93
  have w7 := w6.shift q6.below
  have q7 := pop o q6.dest q6.ptr w7.first 0x5d (by unfold PopOpcode; decide) (by decide) b20bd95
  have w8 := w7.shift q7.below
  have p : reg (stage r (k+7)) 4 = sp := by
    have := q7.ptr
    simp only [execBase, BitVec.sub_add_cancel] at this
    exact this
  have top := w8.first
  simp only [execBase, BitVec.sub_add_cancel] at top
  have last := leave o q7.dest p top low b20bd96
  refine ⟨last.dest, last.val, ?_, ?_, ((((((q1.still.trans q2.still).trans q3.still).trans q4.still).trans q5.still).trans q6.still).trans q7.still).trans last.still⟩
  ·
    exact (last.other 0 (by decide)).trans ((q7.regs 0 (by decide) (by decide)).trans ((q6.regs 0 (by decide) (by decide)).trans ((q5.regs 0 (by decide) (by decide)).trans ((q4.regs 0 (by decide) (by decide)).trans ((q3.regs 0 (by decide) (by decide)).trans ((q2.regs 0 (by decide) (by decide)).trans (q1.other 0 (by decide))))))))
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

end Channel
end JobChannel.HTTPS.Agent.Low
