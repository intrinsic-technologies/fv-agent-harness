import Harness.Proofs.PipeSyscallExecution
import X86Proofs.Instructions.Sub.Generated.RR.Triple
import X86Proofs.Instructions.Imul.Generated.RRImm32.Triple
import X86Proofs.Instructions.Cmov.Generated.RR.Triple
import X86Proofs.Instructions.And.Generated.Imm32.Triple
import X86Proofs.Instructions.Mov.Generated.R8.Triple
import X86Proofs.Instructions.Not.Generated.R.Triple
import X86Proofs.Instructions.Add.Generated.Imm32.Triple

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

theorem op58d9 (o : Ordinary r) (h : Reached r k root p) (part : Slice p [0x48,0xc1,0xef,0x04]) :
    Changed r k root (p+4) 7 (reg (stage r k) 7 >>> 4) ∧
      cc (stage r (k+1)) 4 = decide (reg (stage r k) 7 >>> 4 = 0) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h (p+4)
    (shr_r64_imm8_effect_step p 0x48 0xef 4 (by decide) rfl rfl)
    (shr_r64_imm8_effect_exact p 0x48 0xef 4 (by decide) rfl rfl)
    h.pc part rfl rfl
  have zero : (flags t).ZF = ((reg (stage r k) 7 >>> 4) == 0) := e.flags.2.2.2.1
  refine ⟨Fetched.change step o e.writes ?_,?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.flags,.rip]; simp; exact ne) rfl
  rw [(Fetched.result step o).next o]
  change cc t 4 = decide (reg (stage r k) 7 >>> 4 = 0)
  rw [cc,condHolds_4,zero,Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_eq]

theorem op58f9 (o : Ordinary r) (h : Reached r k root p) (part : Slice p [0x48,0xbf,0x00,0x30,0x00,0x00,0x00,0x80,0xff,0xff]) :
    Changed r k root (p+10) 7 (0xffff800000003000) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h (p+10)
    (mov_r64_imm64_effect_step p 0x48 0xbf (by decide) (by unfold MovImmOpcode; decide) 0xffff800000003000)
    (mov_r64_imm64_effect_exact p 0x48 0xbf (by decide) (by unfold MovImmOpcode; decide) 0xffff800000003000)
    h.pc part rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem op5922 (o : Ordinary r) (h : Reached r k root p) (part : Slice p [0x48,0x89,0xe5]) :
    Changed r k root (p+3) 5 (reg (stage r k) 4) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h (p+3)
    (mov_r64_r64_effect_step p 0x48 0xe5 (by decide) rfl)
    (mov_r64_r64_effect_exact p 0x48 0xe5 (by decide) rfl)
    h.pc part rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 5,.rip]; simp; exact ne) rfl

end Transfer
end JobChannel.HTTPS.Agent.Low
