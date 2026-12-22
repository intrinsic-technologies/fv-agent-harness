import Harness.Proofs.FrameBase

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

variable {ret : Word} {depth : Nat} {wr : Bool} {entry : Nat}

structure Prepared (r : KernelRun) (k l : Nat) (root q ret : Word) (wr : Bool)
    (depth : Nat) : Prop where
  dest : Reached r l root q
  over : Over r k l
  high : Held r k l
  stack : Returning r k l wr ret
  space : Space (r.state l).cpu.external (reg (stage r l) 4) depth
  regs : ∀ j, j ≠ 0 → j ≠ 4 → j ≠ 5 → reg (stage r l) j = reg (stage r k) j

theorem readStart (o : Ordinary r) (a : Entering r k root 0x202520 ret (depth+7)) :
    Prepared r k (k+9) root 0x202535 ret false depth := by
  have s0 := a.stack
  have h0 : Pushed r (k+0) root 0x202521 (reg (stage r (k+0)) 4 - 8)
      (reg (stage r (k+0)) 5) :=
    push o a.dest rfl s0.free.fst 0x55
      (by unfold PushOpcode; decide) (by constructor; decide; decide; kernel_rfl)
  have s1 := s0.push h0
  have h1 := readRbp o h0.dest
  have s2 := s1.still h1.still (h1.other 4 (by decide))
  have h2 : Pushed r (k+2) root 0x202526 (reg (stage r (k+2)) 4 - 8)
      (reg (stage r (k+2)) 15) :=
    pushHi o h1.dest rfl s2.free.fst 0x57
      (by unfold PushOpcode; decide) (by constructor; decide; decide; kernel_rfl)
  have s3 := s2.push h2
  rw [h1.other 15 (by decide),
      h0.regs 15 (by decide)] at s3
  have h3 : Pushed r (k+3) root 0x202528 (reg (stage r (k+3)) 4 - 8)
      (reg (stage r (k+3)) 14) :=
    pushHi o h2.dest rfl s3.free.fst 0x56
      (by unfold PushOpcode; decide) (by constructor; decide; decide; kernel_rfl)
  have s4 := s3.push h3
  rw [h2.regs 14 (by decide),
      h1.other 14 (by decide),
      h0.regs 14 (by decide)] at s4
  have h4 : Pushed r (k+4) root 0x20252a (reg (stage r (k+4)) 4 - 8)
      (reg (stage r (k+4)) 13) :=
    pushHi o h3.dest rfl s4.free.fst 0x55
      (by unfold PushOpcode; decide) (by constructor; decide; decide; kernel_rfl)
  have s5 := s4.push h4
  rw [h3.regs 13 (by decide),
      h2.regs 13 (by decide),
      h1.other 13 (by decide),
      h0.regs 13 (by decide)] at s5
  have h5 : Pushed r (k+5) root 0x20252c (reg (stage r (k+5)) 4 - 8)
      (reg (stage r (k+5)) 12) :=
    pushHi o h4.dest rfl s5.free.fst 0x54
      (by unfold PushOpcode; decide) (by constructor; decide; decide; kernel_rfl)
  have s6 := s5.push h5
  rw [h4.regs 12 (by decide),
      h3.regs 12 (by decide),
      h2.regs 12 (by decide),
      h1.other 12 (by decide),
      h0.regs 12 (by decide)] at s6
  have h6 : Pushed r (k+6) root 0x20252d (reg (stage r (k+6)) 4 - 8)
      (reg (stage r (k+6)) 3) :=
    push o h5.dest rfl s6.free.fst 0x53
      (by unfold PushOpcode; decide) (by constructor; decide; decide; kernel_rfl)
  have s7 := s6.push h6
  rw [h5.regs 3 (by decide),
      h4.regs 3 (by decide),
      h3.regs 3 (by decide),
      h2.regs 3 (by decide),
      h1.other 3 (by decide),
      h0.regs 3 (by decide)] at s7
  have h7 : Pushed r (k+7) root 0x20252e (reg (stage r (k+7)) 4 - 8)
      (reg (stage r (k+7)) 0) :=
    push o h6.dest rfl s7.free.fst 0x50
      (by unfold PushOpcode; decide) (by constructor; decide; decide; kernel_rfl)
  have s8 := s7.push h7
  rw [h6.regs 0 (by decide),
      h5.regs 0 (by decide),
      h4.regs 0 (by decide),
      h3.regs 0 (by decide),
      h2.regs 0 (by decide),
      h1.other 0 (by decide),
      h0.regs 0 (by decide)] at s8
  have h8 := badFdRead o h7.dest
  have s9 := s8.still h8.still (h8.other 4 (by decide))
  have saved (j : BitVec 5) (zero : j ≠ 0) (sp : j ≠ 4) (bp : j ≠ 5) :
      reg (stage r (k+9)) j = reg (stage r k) j := by
    rw [h8.other j zero,
      h7.regs j sp,
      h6.regs j sp,
      h5.regs j sp,
      h4.regs j sp,
      h3.regs j sp,
      h2.regs j sp,
      h1.other j bp,
      h0.regs j sp]
    rfl
  have pos : reg (stage r (k+9)) 4 = reg (stage r k) 4 - 56 := by
    rw [h8.other 4 (by decide),h7.ptr,h6.ptr,h5.ptr,h4.ptr,h3.ptr,h2.ptr,h1.other 4 (by decide),h0.ptr]
    simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
    exact congrArg (reg (stage r k) 4 + ·) (by decide)
  refine ⟨h8.dest,((((((((h0.over.trans (Over.plain h1.still)).trans h2.over).trans h3.over).trans h4.over).trans h5.over).trans h6.over).trans h7.over).trans (Over.plain h8.still)),
    ((((((((h8.high.trans h7.high).trans h6.high).trans h5.high).trans h4.high).trans h3.high).trans h2.high).trans h1.high).trans h0.high),
    ⟨a.low,pos,s9.words,?_⟩,s9.free,saved⟩
  intro eq; cases eq

theorem writeStart (o : Ordinary r) (a : Entering r k root 0x202720 ret (depth+3)) :
    Prepared r k (k+5) root 0x20272e ret true depth := by
  have s0 := a.stack
  have h0 : Pushed r (k+0) root 0x202721 (reg (stage r (k+0)) 4 - 8)
      (reg (stage r (k+0)) 5) :=
    push o a.dest rfl s0.free.fst 0x55
      (by unfold PushOpcode; decide) (by constructor; decide; decide; kernel_rfl)
  have s1 := s0.push h0
  have h1 := writeRbp o h0.dest
  have s2 := s1.still h1.still (h1.other 4 (by decide))
  have h2 : Pushed r (k+2) root 0x202726 (reg (stage r (k+2)) 4 - 8)
      (reg (stage r (k+2)) 14) :=
    pushHi o h1.dest rfl s2.free.fst 0x56
      (by unfold PushOpcode; decide) (by constructor; decide; decide; kernel_rfl)
  have s3 := s2.push h2
  rw [h1.other 14 (by decide),
      h0.regs 14 (by decide)] at s3
  have h3 : Pushed r (k+3) root 0x202727 (reg (stage r (k+3)) 4 - 8)
      (reg (stage r (k+3)) 3) :=
    push o h2.dest rfl s3.free.fst 0x53
      (by unfold PushOpcode; decide) (by constructor; decide; decide; kernel_rfl)
  have s4 := s3.push h3
  rw [h2.regs 3 (by decide),
      h1.other 3 (by decide),
      h0.regs 3 (by decide)] at s4
  have h4 := badFdWrite o h3.dest
  have s5 := s4.still h4.still (h4.other 4 (by decide))
  have saved (j : BitVec 5) (zero : j ≠ 0) (sp : j ≠ 4) (bp : j ≠ 5) :
      reg (stage r (k+5)) j = reg (stage r k) j := by
    rw [h4.other j zero,
      h3.regs j sp,
      h2.regs j sp,
      h1.other j bp,
      h0.regs j sp]
    rfl
  have pos : reg (stage r (k+5)) 4 = reg (stage r k) 4 - 24 := by
    rw [h4.other 4 (by decide),h3.ptr,h2.ptr,h1.other 4 (by decide),h0.ptr]
    simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
    exact congrArg (reg (stage r k) 4 + ·) (by decide)
  refine ⟨h4.dest,((((h0.over.trans (Over.plain h1.still)).trans h2.over).trans h3.over).trans (Over.plain h4.still)),
    ((((h4.high.trans h3.high).trans h2.high).trans h1.high).trans h0.high),
    ⟨a.low,pos,s5.words,?_⟩,s5.free,saved⟩
  intro _ j hj
  obtain ⟨e0,e4,e5⟩ := (by decide +kernel : ∀ j : BitVec 5, upper j → j ≠ 0 ∧ j ≠ 4 ∧ j ≠ 5) j hj
  exact saved j e0 e4 e5

end JobChannel.HTTPS.Agent.Low
