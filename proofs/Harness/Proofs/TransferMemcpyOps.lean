import Harness.Proofs.PipeSyscallExecution
import X86Proofs.Instructions.Nop.Triple
import X86Proofs.Instructions.Inc.Generated.R.Triple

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

theorem op6e64 (o : Ordinary r) (h : Reached r k root p) (part : Slice p [0x48,0x89,0xf8]) :
    Changed r k root (p+3) 0 (reg (stage r k) 7) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h (p+3)
    (mov_r64_r64_effect_step p 0x48 0xf8 (by decide) rfl)
    (mov_r64_r64_effect_exact p 0x48 0xf8 (by decide) rfl)
    h.pc part rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem op6e6c (o : Ordinary r) (h : Reached r k root p) (part : Slice p [0x31,0xc9]) :
    Changed r k root (p+2) 1 (0) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h (p+2)
    (xor_r32_r32_effect_step p 0xc9 rfl)
    (xor_r32_r32_effect_exact p 0xc9 rfl)
    h.pc part rfl rfl
  have val : reg t 1 = (lo (stage r k) 1 ^^^ lo (stage r k) 1).setWidth 64 := e.writes
  rw [BitVec.xor_self] at val
  refine Fetched.change step o val ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl

theorem alignBytes (o : Ordinary r) (h : Reached r k root p) (part : Slice p [0x66,0x90]) :
    Retained r k root (p+2) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h (p+2)
    (nop_66_effect_step p)
    (nop_66_effect_exact p)
    h.pc part rfl rfl
  refine Fetched.keep step o (fun j => e.agrees.agree (.reg j) (by simp) rfl)

theorem op6e78 (o : Ordinary r) (h : Reached r k root p) (part : Slice p [0x48,0xff,0xc1]) :
    Changed r k root (p+3) 1 (reg (stage r k) 1 + 1) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h (p+3)
    (inc_r64_effect_step p 0x48 0xc1 (by decide) rfl rfl)
    (inc_r64_effect_exact p 0x48 0xc1 (by decide) rfl rfl)
    h.pc part rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl

theorem op6e7b (o : Ordinary r) (h : Reached r k root p) (part : Slice p [0x48,0x39,0xca]) :
    Retained r k root (p+3) ∧
      flags (stage r (k+1)) = cmpSpec (reg (stage r k) 2) (reg (stage r k) 1) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h (p+3)
    (cmp_r64_r64_effect_step p 0x48 0xca (by decide) rfl)
    (cmp_r64_r64_effect_exact p 0x48 0xca (by decide) rfl)
    h.pc part rfl rfl
  refine ⟨Fetched.keep step o (fun j => e.agrees.agree (.reg j) (by simp) rfl),?_⟩
  rw [(Fetched.result step o).next o]
  change flags t = cmpSpec (reg (stage r k) 2) (reg (stage r k) 1)
  exact exactFlags e.flags

end Transfer
end JobChannel.HTTPS.Agent.Low
