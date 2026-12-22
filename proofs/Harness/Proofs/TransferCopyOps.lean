import Harness.Proofs.PipeSyscallExecution
import X86Proofs.Instructions.Sub.Generated.RR.Triple
import X86Proofs.Instructions.Imul.Generated.RRImm32.Triple
import X86Proofs.Instructions.Cmov.Generated.RR.Triple
import X86Proofs.Instructions.And.Generated.Imm32.Triple
import X86Proofs.Instructions.Not.Generated.R.Triple
import X86Proofs.Instructions.Test.Generated.R8Imm8.Triple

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

theorem op5987 (o : Ordinary r) (h : Reached r k root p) (part : Slice p [0x48,0x85,0xc9]) :
    Retained r k root (p+3) ∧
      cc (stage r (k+1)) 4 = decide (reg (stage r k) 1 = 0) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h (p+3)
    (test_r64_r64_effect_step p 0x48 0xc9 (by decide) rfl)
    (test_r64_r64_effect_exact p 0x48 0xc9 (by decide) rfl)
    h.pc part rfl rfl
  have zero : (flags t).ZF = ((reg (stage r k) 1 &&& reg (stage r k) 1) == 0) := e.flags.2.2.2.1
  refine ⟨Fetched.keep step o (fun j => e.agrees.agree (.reg j) (by simp) rfl),?_⟩
  rw [(Fetched.result step o).next o]
  change cc t 4 = decide (reg (stage r k) 1 = 0)
  rw [cc,condHolds_4,zero,BitVec.and_self,Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_eq]

theorem op59e5 (o : Ordinary r) (h : Reached r k root p) (part : Slice p [0x49,0x89,0xf0]) :
    Changed r k root (p+3) 8 (reg (stage r k) 6) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h (p+3)
    (mov_r64_r64_effect_step p 0x49 0xf0 (by decide) rfl)
    (mov_r64_r64_effect_exact p 0x49 0xf0 (by decide) rfl)
    h.pc part rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 8,.rip]; simp; exact ne) rfl

theorem op59e8 (o : Ordinary r) (h : Reached r k root p) (part : Slice p [0x49,0xc1,0xe8,0x20]) :
    Changed r k root (p+4) 8 (reg (stage r k) 8 >>> 32) ∧
      cc (stage r (k+1)) 4 = decide (reg (stage r k) 8 >>> 32 = 0) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h (p+4)
    (shr_r64_imm8_effect_step p 0x49 0xe8 32 (by decide) rfl rfl)
    (shr_r64_imm8_effect_exact p 0x49 0xe8 32 (by decide) rfl rfl)
    h.pc part rfl rfl
  have zero : (flags t).ZF = ((reg (stage r k) 8 >>> 32) == 0) := e.flags.2.2.2.1
  refine ⟨Fetched.change step o e.writes ?_,?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 8,.flags,.rip]; simp; exact ne) rfl
  rw [(Fetched.result step o).next o]
  change cc t 4 = decide (reg (stage r k) 8 >>> 32 = 0)
  rw [cc,condHolds_4,zero,Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_eq]

theorem op59ec (o : Ordinary r) (h : Reached r k root p) (part : Slice p [0x48,0xb9,0x00,0x30,0x00,0x00,0x00,0x80,0xff,0xff]) :
    Changed r k root (p+10) 1 (0xffff800000003000) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h (p+10)
    (mov_r64_imm64_effect_step p 0x48 0xb9 (by decide) (by unfold MovImmOpcode; decide) 0xffff800000003000)
    (mov_r64_imm64_effect_exact p 0x48 0xb9 (by decide) (by unfold MovImmOpcode; decide) 0xffff800000003000)
    h.pc part rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem op59f6 (o : Ordinary r) (h : Reached r k root p) (part : Slice p [0x48,0x01,0xd1]) :
    Changed r k root (p+3) 1 (reg (stage r k) 1 + reg (stage r k) 2) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h (p+3)
    (add_r64_r64_effect_step p 0x48 0xd1 (by decide) rfl)
    (add_r64_r64_effect_exact p 0x48 0xd1 (by decide) rfl)
    h.pc part rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl

theorem op59f9 (o : Ordinary r) (h : Reached r k root p) (part : Slice p [0x4d,0x85,0xc0]) :
    Retained r k root (p+3) ∧
      cc (stage r (k+1)) 4 = decide (reg (stage r k) 8 = 0) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h (p+3)
    (test_r64_r64_effect_step p 0x4d 0xc0 (by decide) rfl)
    (test_r64_r64_effect_exact p 0x4d 0xc0 (by decide) rfl)
    h.pc part rfl rfl
  have zero : (flags t).ZF = ((reg (stage r k) 8 &&& reg (stage r k) 8) == 0) := e.flags.2.2.2.1
  refine ⟨Fetched.keep step o (fun j => e.agrees.agree (.reg j) (by simp) rfl),?_⟩
  rw [(Fetched.result step o).next o]
  change cc t 4 = decide (reg (stage r k) 8 = 0)
  rw [cc,condHolds_4,zero,BitVec.and_self,Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_eq]

theorem op59fc (o : Ordinary r) (h : Reached r k root p) (part : Slice p [0x48,0x0f,0x44,0xce]) :
    Changed r k root (p+4) 1 (if cc (stage r k) 4 then reg (stage r k) 6 else reg (stage r k) 1) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h (p+4)
    (cmov_r64_r64_effect_step p 4 0x48 (by decide) 0xce rfl (cc (stage r k) 4))
    (cmov_r64_r64_effect_exact p 4 0x48 (by decide) 0xce rfl (cc (stage r k) 4))
    ⟨h.pc,rfl⟩ part rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

end Transfer
end JobChannel.HTTPS.Agent.Low
