import Harness.Proofs.PipeSyscallExecution
import X86Proofs.Instructions.Sub.Generated.RR.Triple
import X86Proofs.Instructions.Cmp.Generated.Imm8.Triple
import X86Proofs.Instructions.Cmov.Generated.RR.Triple
import X86Proofs.Instructions.Not.Generated.R.Triple
import X86Proofs.Instructions.Test.Generated.AccImm8.Triple
import X86Proofs.Instructions.And.Generated.RR.Triple
import X86Proofs.Instructions.And.Generated.AccImm32.Triple
import X86Proofs.Instructions.Or.Generated.RR.Triple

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

theorem op5a45 (o : Ordinary r) (h : Reached r k root p) (part : Slice p [0xb8,0x10,0xd2,0x20,0x00]) :
    Changed r k root (p+5) 0 (0x0020d210) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h (p+5)
    (mov_r32_imm32_effect_step p 0xb8 (by unfold MovImmOpcode; decide) 0x0020d210)
    (mov_r32_imm32_effect_exact p 0xb8 (by unfold MovImmOpcode; decide) 0x0020d210)
    h.pc part rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem op5a4a (o : Ordinary r) (h : Reached r k root p) (part : Slice p [0x48,0x29,0xc7]) :
    Changed r k root (p+3) 7 (reg (stage r k) 7 - reg (stage r k) 0) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h (p+3)
    (sub_r64_r64_effect_step p 0x48 0xc7 (by decide) rfl)
    (sub_r64_r64_effect_exact p 0x48 0xc7 (by decide) rfl)
    h.pc part rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.flags,.rip]; simp; exact ne) rfl

theorem op5a60 (o : Ordinary r) (h : Reached r k root p) (part : Slice p [0x4d,0x85,0xe4]) :
    Retained r k root (p+3) ∧
      cc (stage r (k+1)) 4 = decide (reg (stage r k) 12 = 0) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h (p+3)
    (test_r64_r64_effect_step p 0x4d 0xe4 (by decide) rfl)
    (test_r64_r64_effect_exact p 0x4d 0xe4 (by decide) rfl)
    h.pc part rfl rfl
  have zero : (flags t).ZF = ((reg (stage r k) 12 &&& reg (stage r k) 12) == 0) := e.flags.2.2.2.1
  refine ⟨Fetched.keep step o (fun j => e.agrees.agree (.reg j) (by simp) rfl),?_⟩
  rw [(Fetched.result step o).next o]
  change cc t 4 = decide (reg (stage r k) 12 = 0)
  rw [cc,condHolds_4,zero,BitVec.and_self,Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_eq]

theorem op5a92 (o : Ordinary r) (h : Reached r k root p) (part : Slice p [0x48,0x89,0xca]) :
    Changed r k root (p+3) 2 (reg (stage r k) 1) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h (p+3)
    (mov_r64_r64_effect_step p 0x48 0xca (by decide) rfl)
    (mov_r64_r64_effect_exact p 0x48 0xca (by decide) rfl)
    h.pc part rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem op5aa3 (o : Ordinary r) (h : Reached r k root p) (part : Slice p [0x48,0x01,0xf0]) :
    Changed r k root (p+3) 0 (reg (stage r k) 0 + reg (stage r k) 6) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h (p+3)
    (add_r64_r64_effect_step p 0x48 0xf0 (by decide) rfl)
    (add_r64_r64_effect_exact p 0x48 0xf0 (by decide) rfl)
    h.pc part rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem op5af4 (o : Ordinary r) (h : Reached r k root p) (part : Slice p [0x25,0xff,0x0f,0x00,0x00]) :
    Changed r k root (p+5) 0 ((lo (stage r k) 0 &&& 4095).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h (p+5)
    (and_eax_imm32_effect_step p 0x00000fff)
    (and_eax_imm32_effect_exact p 0x00000fff)
    h.pc part rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

end Transfer
end JobChannel.HTTPS.Agent.Low
