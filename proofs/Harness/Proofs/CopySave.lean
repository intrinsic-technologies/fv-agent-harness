import Harness.Proofs.MemcpyCall
import Harness.Proofs.HybridBytes
import X86Proofs.Instructions.Sub.Generated.Imm8.Triple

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

open X86Proofs.VM Loop
namespace Transfer
variable {u l j pos : Nat} {mem mem' : Ram} {buf : Word}
variable {who : Fin 16}
open _root_.JobChannel.Harness (chunkMax)
open Pipes (Over Static Above)
open JobChannel.HTTPS.Agent.Low.Direct (atOffset)
variable {d : Bool} {sp ret hub : Word}
open JobChannel.HTTPS.Agent.Low.Direct (Flow StackPart Batch Moved Mapped Place virtualAt stackBelow)
variable {entry : Nat} {src dst : Nat → Word}

private theorem copyPC_eq (h : Reached r k root p) (eq : p = q) : Reached r k root q := eq ▸ h

theorem reserveLocals (o : Ordinary r) (h : Reached r k root p) (part : Slice p [0x48,0x83,0xec,0x18]) :
    Changed r k root (p+4) 4 (reg (stage r k) 4 - 0x18) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h (p+4)
    (sub_r64_imm8_effect_step p 0x48 0xec 0x18 (by decide) rfl rfl)
    (sub_r64_imm8_effect_exact p 0x48 0xec 0x18 (by decide) rfl rfl)
    h.pc part rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 4,.flags,.rip]; simp; exact ne) rfl

structure Saved (r : KernelRun) (k l : Nat) (root ret : Word) (d : Bool) : Prop where
  dest : Reached r l root (atOffset d 0x205981)
  flow : Flow r k l (StackPart (reg (stage r k) 4))
  room : Space (r.state l).cpu.external (reg (stage r l) 4 + 24) 5
  stack : Words (r.state l).cpu.external (reg (stage r l) 4 + 24) (readStack r k ret).tail
  pos : reg (stage r l) 4 = reg (stage r k) 4 - 72
  bp : reg (stage r l) 5 = reg (stage r k) 4 - 8
  regs : ∀ j, j ≠ 4 → j ≠ 5 → reg (stage r l) j = reg (stage r k) j

theorem pushAt {w : Word} (h : Pushed r k root q (reg (stage r k) 4 - 8) w)
    (top : (reg (stage r k) 4).toNat ≤ sp.toNat) :
    Flow r k (k+1) (StackPart sp) ∧ (reg (stage r (k+1)) 4).toNat ≤ sp.toNat := by
  have eq := stackBelow h.entry
  exact ⟨Flow.push h (by omega),by rw [h.ptr]; omega⟩

theorem save (o : Ordinary r) (a : Entering r k root (atOffset d 0x205970) ret 11) :
    Saved r k (k+8) root ret d := by
  have s0 := a.stack
  have h0 : Pushed r k root (atOffset d 0x205970 + 1) (reg (stage r k) 4 - 8)
      (reg (stage r k) 5) :=
    push o a.dest rfl s0.free.fst 0x55
      (by unfold PushOpcode; decide) (by cases d <;> (constructor; decide; decide; kernel_rfl))
  have s1 := s0.push h0
  have h1 := op5922 o (p := atOffset d 0x205971) (copyPC_eq h0.dest (by cases d <;> rfl)) (by cases d <;> (constructor; decide; decide; kernel_rfl))
  have s2 := s1.still h1.still (h1.other 4 (by decide))
  have h2 : Pushed r (k+2) root (atOffset d 0x205974 + 2) (reg (stage r (k+2)) 4 - 8)
      (reg (stage r (k+2)) 15) :=
    pushHi o (p := atOffset d 0x205974) (copyPC_eq h1.dest (by cases d <;> rfl)) rfl s2.free.fst 0x57
      (by unfold PushOpcode; decide) (by cases d <;> (constructor; decide; decide; kernel_rfl))
  have s3 := s2.push h2
  rw [h1.other 15 (by decide),
      h0.regs 15 (by decide)] at s3
  have h3 : Pushed r (k+3) root (atOffset d 0x205976 + 2) (reg (stage r (k+3)) 4 - 8)
      (reg (stage r (k+3)) 14) :=
    pushHi o (p := atOffset d 0x205976) (copyPC_eq h2.dest (by cases d <;> rfl)) rfl s3.free.fst 0x56
      (by unfold PushOpcode; decide) (by cases d <;> (constructor; decide; decide; kernel_rfl))
  have s4 := s3.push h3
  rw [h2.regs 14 (by decide),
      h1.other 14 (by decide),
      h0.regs 14 (by decide)] at s4
  have h4 : Pushed r (k+4) root (atOffset d 0x205978 + 2) (reg (stage r (k+4)) 4 - 8)
      (reg (stage r (k+4)) 13) :=
    pushHi o (p := atOffset d 0x205978) (copyPC_eq h3.dest (by cases d <;> rfl)) rfl s4.free.fst 0x55
      (by unfold PushOpcode; decide) (by cases d <;> (constructor; decide; decide; kernel_rfl))
  have s5 := s4.push h4
  rw [h3.regs 13 (by decide),
      h2.regs 13 (by decide),
      h1.other 13 (by decide),
      h0.regs 13 (by decide)] at s5
  have h5 : Pushed r (k+5) root (atOffset d 0x20597a + 2) (reg (stage r (k+5)) 4 - 8)
      (reg (stage r (k+5)) 12) :=
    pushHi o (p := atOffset d 0x20597a) (copyPC_eq h4.dest (by cases d <;> rfl)) rfl s5.free.fst 0x54
      (by unfold PushOpcode; decide) (by cases d <;> (constructor; decide; decide; kernel_rfl))
  have s6 := s5.push h5
  rw [h4.regs 12 (by decide),
      h3.regs 12 (by decide),
      h2.regs 12 (by decide),
      h1.other 12 (by decide),
      h0.regs 12 (by decide)] at s6
  have h6 : Pushed r (k+6) root (atOffset d 0x20597c + 1) (reg (stage r (k+6)) 4 - 8)
      (reg (stage r (k+6)) 3) :=
    push o (p := atOffset d 0x20597c) (copyPC_eq h5.dest (by cases d <;> rfl)) rfl s6.free.fst 0x53
      (by unfold PushOpcode; decide) (by cases d <;> (constructor; decide; decide; kernel_rfl))
  have s7 := s6.push h6
  rw [h5.regs 3 (by decide),
      h4.regs 3 (by decide),
      h3.regs 3 (by decide),
      h2.regs 3 (by decide),
      h1.other 3 (by decide),
      h0.regs 3 (by decide)] at s7
  have h7 := reserveLocals o (p := atOffset d 0x20597d)
    (copyPC_eq h6.dest (by cases d <;> rfl))
    (by cases d; exact HybridBytes.b20597d; exact HybridBytes.b205b9d)
  have room : Space (r.state (k+8)).cpu.external (reg (stage r (k+8)) 4 + 24) 5 := by
    rw [h7.val,BitVec.sub_add_cancel]
    exact s7.free.move fun _ c => c.transport h7.still.frame
  have saved : Words (r.state (k+8)).cpu.external (reg (stage r (k+8)) 4 + 24)
      (readStack r k ret).tail := by
    rw [h7.val,BitVec.sub_add_cancel]
    exact s7.words.above (.plain h7.still.frame)
  obtain ⟨p0,b1⟩ := pushAt (sp := reg (stage r k) 4) h0 (Nat.le_refl _)
  obtain ⟨p2,b3⟩ := pushAt h2 (by rw [h1.other 4 (by decide)]; exact b1 :
    (reg (stage r (k+2)) 4).toNat ≤ (reg (stage r k) 4).toNat)
  obtain ⟨p3,b4⟩ := pushAt h3 b3
  obtain ⟨p4,b5⟩ := pushAt h4 b4
  obtain ⟨p5,b6⟩ := pushAt h5 b5
  obtain ⟨p6,b7⟩ := pushAt h6 b6
  have front : Flow r k (k+8) (StackPart (reg (stage r k) 4)) :=
    ((p0.trans (.plain h1.still)).trans (p2.trans p3)).trans
      ((p4.trans p5).trans (p6.trans (.plain h7.still)))
  have pos : reg (stage r (k+8)) 4 = reg (stage r k) 4 - 72 := by
    rw [h7.val,h6.ptr,h5.ptr,h4.ptr,h3.ptr,h2.ptr,h1.other 4 (by decide),h0.ptr]
    simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
    exact congrArg (reg (stage r k) 4 + ·) (by decide)
  refine ⟨copyPC_eq h7.dest (by cases d <;> rfl),front,room,saved,pos,?_,?_⟩
  · rw [h7.other 5 (by decide),h6.regs 5 (by decide),h5.regs 5 (by decide),
        h4.regs 5 (by decide),h3.regs 5 (by decide),h2.regs 5 (by decide),h1.val,h0.ptr]
  · intro j sp bp
    rw [h7.other j sp,h6.regs j sp,h5.regs j sp,h4.regs j sp,h3.regs j sp,
        h2.regs j sp,h1.other j bp,h0.regs j sp]

end Transfer
end JobChannel.HTTPS.Agent.Low
