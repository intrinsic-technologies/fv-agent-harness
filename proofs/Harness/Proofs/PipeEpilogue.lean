import Harness.Proofs.PipeReturnValues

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
variable {u l : Nat} {w : Word} {mem mem' : Ram}

variable {entry : Nat} {ret v0 : Word}

def readStack (r : KernelRun) (entry : Nat) (ret : Word) : List Word :=
  let s := stage r entry
  [reg s 0,reg s 3,reg s 12,reg s 13,reg s 14,reg s 15,reg s 5,ret]

def writeStack (r : KernelRun) (entry : Nat) (ret : Word) : List Word :=
  let s := stage r entry
  [reg s 3,reg s 14,reg s 5,ret]

structure Unwound (r : KernelRun) (entry k l : Nat) (root ret v : Word) : Prop where
  steps : Still r k l
  dest : Reached r l root ret
  ptr : reg (stage r l) 4 = reg (stage r entry) 4 + 8
  answer : reg (stage r l) 0 = v
  saved : ∀ j, callee j → j ≠ 4 → reg (stage r l) j = reg (stage r entry) j

theorem readExit (o : Ordinary r) (h : Reached r k root 0x202686)
    (pos : reg (stage r k) 4 = reg (stage r entry) 4 - 56)
    (cells : Words (r.state k).cpu.external (reg (stage r k) 4) (readStack r entry ret))
    (low : ret.toNat < 2^32) :
    Unwound r entry k (k+8) root ret (reg (stage r k) 0) := by
  have w0 := cells
  unfold readStack at w0
  have h0 := skipPad o h
  have w1 := w0.shift h0.below
  have h1 : Popped r (k+1) root 0x20268b (reg (stage r k) 4+8) 3 (reg (stage r entry) 3) :=
    pop o h0.dest h0.val w1.first 0x5b (by unfold PopOpcode; decide) (by decide)
      (by constructor; decide; decide; kernel_rfl)
  have w2 := w1.shift h1.below
  have h2 : Popped r (k+2) root 0x20268d (reg (stage r k) 4+8+8) 12 (reg (stage r entry) 12) :=
    popHi o h1.dest h1.ptr w2.first 0x5c (by unfold PopOpcode; decide) (by decide)
      (by constructor; decide; decide; kernel_rfl)
  have w3 := w2.shift h2.below
  have h3 : Popped r (k+3) root 0x20268f (reg (stage r k) 4+8+8+8) 13 (reg (stage r entry) 13) :=
    popHi o h2.dest h2.ptr w3.first 0x5d (by unfold PopOpcode; decide) (by decide)
      (by constructor; decide; decide; kernel_rfl)
  have w4 := w3.shift h3.below
  have h4 : Popped r (k+4) root 0x202691 (reg (stage r k) 4+8+8+8+8) 14 (reg (stage r entry) 14) :=
    popHi o h3.dest h3.ptr w4.first 0x5e (by unfold PopOpcode; decide) (by decide)
      (by constructor; decide; decide; kernel_rfl)
  have w5 := w4.shift h4.below
  have h5 : Popped r (k+5) root 0x202693 (reg (stage r k) 4+8+8+8+8+8) 15 (reg (stage r entry) 15) :=
    popHi o h4.dest h4.ptr w5.first 0x5f (by unfold PopOpcode; decide) (by decide)
      (by constructor; decide; decide; kernel_rfl)
  have w6 := w5.shift h5.below
  have h6 : Popped r (k+6) root 0x202694 (reg (stage r k) 4+8+8+8+8+8+8) 5 (reg (stage r entry) 5) :=
    pop o h5.dest h5.ptr w6.first 0x5d (by unfold PopOpcode; decide) (by decide)
      (by constructor; decide; decide; kernel_rfl)
  have w7 := w6.shift h6.below
  have retStep := leave o h6.dest h6.ptr w7.first low
    (by constructor; decide; decide; kernel_rfl)
  refine ⟨(((((((h0.still.trans h1.still).trans h2.still).trans h3.still).trans h4.still).trans h5.still).trans h6.still).trans retStep.still),retStep.dest,?_,?_,?_⟩
  · rw [retStep.val,pos]
    change reg (stage r entry) 4 - 56 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 = _
    rw [BitVec.sub_eq_add_neg]
    simp only [BitVec.add_assoc]
    exact congrArg (reg (stage r entry) 4 + ·) (by decide)
  · rw [retStep.other 0 (by decide),
      h6.regs 0 (by decide) (by decide),
      h5.regs 0 (by decide) (by decide),
      h4.regs 0 (by decide) (by decide),
      h3.regs 0 (by decide) (by decide),
      h2.regs 0 (by decide) (by decide),
      h1.regs 0 (by decide) (by decide),
      h0.other 0 (by decide)]
  · intro j good ne
    have split : ∀ j : BitVec 5, callee j → j ≠ 4 →
        j = 3 ∨ j = 5 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 := by decide +kernel
    rcases split j good ne with rfl|rfl|rfl|rfl|rfl|rfl
    · rw [retStep.other 3 (by decide),
        h6.regs 3 (by decide) (by decide),
        h5.regs 3 (by decide) (by decide),
        h4.regs 3 (by decide) (by decide),
        h3.regs 3 (by decide) (by decide),
        h2.regs 3 (by decide) (by decide),
        h1.val]
    · rw [retStep.other 5 (by decide),
        h6.val]
    · rw [retStep.other 12 (by decide),
        h6.regs 12 (by decide) (by decide),
        h5.regs 12 (by decide) (by decide),
        h4.regs 12 (by decide) (by decide),
        h3.regs 12 (by decide) (by decide),
        h2.val]
    · rw [retStep.other 13 (by decide),
        h6.regs 13 (by decide) (by decide),
        h5.regs 13 (by decide) (by decide),
        h4.regs 13 (by decide) (by decide),
        h3.val]
    · rw [retStep.other 14 (by decide),
        h6.regs 14 (by decide) (by decide),
        h5.regs 14 (by decide) (by decide),
        h4.val]
    · rw [retStep.other 15 (by decide),
        h6.regs 15 (by decide) (by decide),
        h5.val]

theorem writeExit (o : Ordinary r) (h : Reached r k root 0x2028b9)
    (pos : reg (stage r k) 4 = reg (stage r entry) 4 - 24)
    (cells : Words (r.state k).cpu.external (reg (stage r k) 4) (writeStack r entry ret))
    (low : ret.toNat < 2^32) (kept : Upper r entry k) :
    Unwound r entry k (k+4) root ret (reg (stage r k) 0) := by
  have w0 := cells
  unfold writeStack at w0
  have h0 : Popped r (k) root 0x2028ba (reg (stage r k) 4) 3 (reg (stage r entry) 3) :=
    pop o h rfl w0.first 0x5b (by unfold PopOpcode; decide) (by decide)
      (by constructor; decide; decide; kernel_rfl)
  have w1 := w0.shift h0.below
  have h1 : Popped r (k+1) root 0x2028bc (reg (stage r k) 4+8) 14 (reg (stage r entry) 14) :=
    popHi o h0.dest h0.ptr w1.first 0x5e (by unfold PopOpcode; decide) (by decide)
      (by constructor; decide; decide; kernel_rfl)
  have w2 := w1.shift h1.below
  have h2 : Popped r (k+2) root 0x2028bd (reg (stage r k) 4+8+8) 5 (reg (stage r entry) 5) :=
    pop o h1.dest h1.ptr w2.first 0x5d (by unfold PopOpcode; decide) (by decide)
      (by constructor; decide; decide; kernel_rfl)
  have w3 := w2.shift h2.below
  have retStep := leave o h2.dest h2.ptr w3.first low
    (by constructor; decide; decide; kernel_rfl)
  refine ⟨(((h0.still.trans h1.still).trans h2.still).trans retStep.still),retStep.dest,?_,?_,?_⟩
  · rw [retStep.val,pos]
    change reg (stage r entry) 4 - 24 + 8 + 8 + 8 + 8 = _
    rw [BitVec.sub_eq_add_neg]
    simp only [BitVec.add_assoc]
    exact congrArg (reg (stage r entry) 4 + ·) (by decide)
  · rw [retStep.other 0 (by decide),
      h2.regs 0 (by decide) (by decide),
      h1.regs 0 (by decide) (by decide),
      h0.regs 0 (by decide) (by decide)]
  · intro j good ne
    have split : ∀ j : BitVec 5, callee j → j ≠ 4 →
        j = 3 ∨ j = 5 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 := by decide +kernel
    rcases split j good ne with rfl|rfl|rfl|rfl|rfl|rfl
    · rw [retStep.other 3 (by decide),
        h2.regs 3 (by decide) (by decide),
        h1.regs 3 (by decide) (by decide),
        h0.val]
    · rw [retStep.other 5 (by decide),
        h2.val]
    · rw [retStep.other 12 (by decide),
        h2.regs 12 (by decide) (by decide),
        h1.regs 12 (by decide) (by decide),
        h0.regs 12 (by decide) (by decide),
        kept 12 (by decide)]
    · rw [retStep.other 13 (by decide),
        h2.regs 13 (by decide) (by decide),
        h1.regs 13 (by decide) (by decide),
        h0.regs 13 (by decide) (by decide),
        kept 13 (by decide)]
    · rw [retStep.other 14 (by decide),
        h2.regs 14 (by decide) (by decide),
        h1.val]
    · rw [retStep.other 15 (by decide),
        h2.regs 15 (by decide) (by decide),
        h1.regs 15 (by decide) (by decide),
        h0.regs 15 (by decide) (by decide),
        kept 15 (by decide)]

end JobChannel.HTTPS.Agent.Low
