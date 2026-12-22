import Harness.Proofs.PipeSyscallExecution
import X86Proofs.Instructions.Sub.Generated.RR.Triple
import X86Proofs.Instructions.Cmov.Generated.RR.Triple
import X86Proofs.Instructions.Test.Generated.R8Imm8.Triple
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
variable {d : Harness.Pipe} {wr : Bool} {entry depth : Nat} {ret : Word}
variable {addr asked : Word}
variable {high : Word} {len : Nat} {response : Word}
variable {j ticks : Nat}
open X86Proofs.VM
namespace Transfer

theorem op5b23 (o : Ordinary r) (h : Reached r k root p) (part : Slice p [0x41,0xbd,0x00,0x10,0x00,0x00]) :
    Changed r k root (p+6) 13 (0x00001000) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h (p+6)
    (mov_r32_imm32_rex_effect_step p 0x41 0xbd (by decide) (by unfold MovImmOpcode; decide) 0x00001000)
    (mov_r32_imm32_rex_effect_exact p 0x41 0xbd (by decide) (by unfold MovImmOpcode; decide) 0x00001000)
    h.pc part rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 13,.rip]; simp; exact ne) rfl

theorem op5b29 (o : Ordinary r) (h : Reached r k root p) (part : Slice p [0x49,0x29,0xc5]) :
    Changed r k root (p+3) 13 (reg (stage r k) 13 - reg (stage r k) 0) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h (p+3)
    (sub_r64_r64_effect_step p 0x49 0xc5 (by decide) rfl)
    (sub_r64_r64_effect_exact p 0x49 0xc5 (by decide) rfl)
    h.pc part rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 13,.flags,.rip]; simp; exact ne) rfl

theorem op5b33 (o : Ordinary r) (h : Reached r k root p) (part : Slice p [0x4c,0x89,0xe0]) :
    Changed r k root (p+3) 0 (reg (stage r k) 12) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h (p+3)
    (mov_r64_r64_effect_step p 0x4c 0xe0 (by decide) rfl)
    (mov_r64_r64_effect_exact p 0x4c 0xe0 (by decide) rfl)
    h.pc part rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem op5b36 (o : Ordinary r) (h : Reached r k root p) (part : Slice p [0x48,0xc1,0xe8,0x20]) :
    Changed r k root (p+4) 0 (reg (stage r k) 0 >>> 32) ∧
      cc (stage r (k+1)) 4 = decide (reg (stage r k) 0 >>> 32 = 0) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h (p+4)
    (shr_r64_imm8_effect_step p 0x48 0xe8 32 (by decide) rfl rfl)
    (shr_r64_imm8_effect_exact p 0x48 0xe8 32 (by decide) rfl rfl)
    h.pc part rfl rfl
  have zero : (flags t).ZF = ((reg (stage r k) 0 >>> 32) == 0) := e.flags.2.2.2.1
  refine ⟨Fetched.change step o e.writes ?_,?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl
  rw [(Fetched.result step o).next o]
  change cc t 4 = decide (reg (stage r k) 0 >>> 32 = 0)
  rw [cc,condHolds_4,zero,Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_eq]

theorem op5b4c (o : Ordinary r) (h : Reached r k root p) (part : Slice p [0x49,0x0f,0x44,0xf4]) :
    Changed r k root (p+4) 6 (if cc (stage r k) 4 then reg (stage r k) 12 else reg (stage r k) 6) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h (p+4)
    (cmov_r64_r64_effect_step p 4 0x49 (by decide) 0xf4 rfl (cc (stage r k) 4))
    (cmov_r64_r64_effect_exact p 4 0x49 (by decide) 0xf4 rfl (cc (stage r k) 4))
    ⟨h.pc,rfl⟩ part rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem op5b53 (o : Ordinary r) (h : Reached r k root p) (part : Slice p [0x4c,0x89,0xea]) :
    Changed r k root (p+3) 2 (reg (stage r k) 13) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h (p+3)
    (mov_r64_r64_effect_step p 0x4c 0xea (by decide) rfl)
    (mov_r64_r64_effect_exact p 0x4c 0xea (by decide) rfl)
    h.pc part rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem op5b5f (o : Ordinary r) (h : Reached r k root p) (part : Slice p [0x4d,0x01,0xee]) :
    Changed r k root (p+3) 14 (reg (stage r k) 14 + reg (stage r k) 13) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h (p+3)
    (add_r64_r64_effect_step p 0x4d 0xee (by decide) rfl)
    (add_r64_r64_effect_exact p 0x4d 0xee (by decide) rfl)
    h.pc part rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 14,.flags,.rip]; simp; exact ne) rfl

theorem releaseLocals (o : Ordinary r) (h : Reached r k root p) (part : Slice p [0x48,0x83,0xc4,0x18]) :
    Changed r k root (p+4) 4 (reg (stage r k) 4 + 0x18) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h (p+4)
    (add_r64_imm8_effect_step p 0x48 0xc4 0x18 (by decide) rfl rfl)
    (add_r64_imm8_effect_exact p 0x48 0xc4 0x18 (by decide) rfl rfl)
    h.pc part rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 4,.flags,.rip]; simp; exact ne) rfl

theorem op5d6c (o : Ordinary r) (h : Reached r k root p) (part : Slice p [0x49,0x0f,0x44,0xfc]) :
    Changed r k root (p+4) 7 (if cc (stage r k) 4 then reg (stage r k) 12 else reg (stage r k) 7) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h (p+4)
    (cmov_r64_r64_effect_step p 4 0x49 (by decide) 0xfc rfl (cc (stage r k) 4))
    (cmov_r64_r64_effect_exact p 4 0x49 (by decide) 0xfc rfl (cc (stage r k) 4))
    ⟨h.pc,rfl⟩ part rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem op5d7f (o : Ordinary r) (h : Reached r k root p) (part : Slice p [0x4d,0x01,0xef]) :
    Changed r k root (p+3) 15 (reg (stage r k) 15 + reg (stage r k) 13) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h (p+3)
    (add_r64_r64_effect_step p 0x4d 0xef (by decide) rfl)
    (add_r64_r64_effect_exact p 0x4d 0xef (by decide) rfl)
    h.pc part rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 15,.flags,.rip]; simp; exact ne) rfl

end Transfer
end JobChannel.HTTPS.Agent.Low
