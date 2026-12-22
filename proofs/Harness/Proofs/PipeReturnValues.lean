import Harness.Proofs.PipeStackFrame
import X86Proofs.Instructions.Add.Generated.Imm8.Triple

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

theorem jump8 (o : Ordinary r) (h : Reached r k root p) (d : BitVec 8)
    (part : Slice p (0xeb :: immBytes 8 d))
    (low : (branchTarget p 2 (d.signExtend 64)).toNat < 2^32) :
    Retained r k root (branchTarget p 2 (d.signExtend 64)) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  letI := stack root
  obtain ⟨t,edge,e⟩ := plain h (branchTarget p 2 (d.signExtend 64))
    (jmp_rel8_effect_step_data p d low)
    (jmp_rel8_effect_exact_data p d low)
    h.pc part rfl rfl
  exact Fetched.keep edge o (fun j => e.agrees.agree (.reg j)
    (by change _ ∉ [Component.rip]; simp) rfl)

theorem jump32 (o : Ordinary r) (h : Reached r k root p) (d : BitVec 32)
    (part : Slice p (0xe9 :: immBytes 32 d))
    (low : (branchTarget p 5 (d.signExtend 64)).toNat < 2^32) :
    Retained r k root (branchTarget p 5 (d.signExtend 64)) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  letI := stack root
  obtain ⟨t,edge,e⟩ := plain h (branchTarget p 5 (d.signExtend 64))
    (jmp_rel32_effect_step_data p d low)
    (jmp_rel32_effect_exact_data p d low)
    h.pc part rfl rfl
  exact Fetched.keep edge o (fun j => e.agrees.agree (.reg j)
    (by change _ ∉ [Component.rip]; simp) rfl)

theorem readAnswerCode : Slice 0x2026fb [0x48,0x89,0xd8] := by
  constructor
  · decide
  · decide
  · kernel_rfl

theorem readAnswer (o : Ordinary r) (h : Reached r k root 0x2026fb) :
    Changed r k root 0x2026fe 0 (reg (stage r k) 3) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2026fe
    (mov_r64_r64_effect_step 0x2026fb 0x48 0xd8 (by decide) rfl)
    (mov_r64_r64_effect_exact 0x2026fb 0x48 0xd8 (by decide) rfl)
    h.pc readAnswerCode rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem writeAnswerCode : Slice 0x2028b6 [0x48,0x89,0xd8] := by
  constructor
  · decide
  · decide
  · kernel_rfl

theorem writeAnswer (o : Ordinary r) (h : Reached r k root 0x2028b6) :
    Changed r k root 0x2028b9 0 (reg (stage r k) 3) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2028b9
    (mov_r64_r64_effect_step 0x2028b6 0x48 0xd8 (by decide) rfl)
    (mov_r64_r64_effect_exact 0x2028b6 0x48 0xd8 (by decide) rfl)
    h.pc writeAnswerCode rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem skipPadCode : Slice 0x202686 [0x48,0x83,0xc4,0x08] := by
  constructor
  · decide
  · decide
  · kernel_rfl

theorem skipPad (o : Ordinary r) (h : Reached r k root 0x202686) :
    Changed r k root 0x20268a 4 (reg (stage r k) 4 + 8) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x20268a
    (add_r64_imm8_effect_step 0x202686 0x48 0xc4 8 (by decide) rfl rfl)
    (add_r64_imm8_effect_exact 0x202686 0x48 0xc4 8 (by decide) rfl rfl)
    h.pc skipPadCode rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 4,.flags,.rip]; simp; exact ne) rfl

end JobChannel.HTTPS.Agent.Low
