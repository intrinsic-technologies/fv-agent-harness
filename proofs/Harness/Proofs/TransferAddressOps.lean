import Harness.Proofs.PipeSyscallExecution
import X86Proofs.Instructions.Lea.Triple
import X86Proofs.Instructions.MovLoad.Triple
import X86Proofs.Instructions.NopMem.Triple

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

theorem op59d6 (o : Ordinary r) (h : Reached r k root p) (part : Slice p [0x48,0x8b,0x14,0xcd,0x20,0xd1,0x20,0x00])
    (rd : Backed (r.state k).cpu.external ((reg (stage r k) 1 <<< 3) + 0x20d120) 8) :
    Changed r k root (p+8) 2 (memLoad (r.state k).cpu.external ((reg (stage r k) 1 <<< 3) + 0x20d120) 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have rd := rd.busData
  obtain ⟨t,step,e⟩ := plain h (p+8)
    (mov_r64_m64_effect_step_data p 0x48 (by decide) 2 (.abs (some 1) 3 0x20d120) (by decide) rfl rfl)
    (mov_r64_m64_effect_exact_data p 0x48 (by decide) 2 (.abs (some 1) 3 0x20d120) (by decide) rfl rfl)
    ⟨h.pc,rd.limit,rd⟩ part rfl rfl
  have val : reg t 2 = (memLoad (stage r k).external ((reg (stage r k) 1 <<< 3) + 0x20d120) 64) := e.writes
  rw [Backed.load (n := 64) rd,stage_ram] at val
  refine Fetched.change step o val ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem op59de (o : Ordinary r) (h : Reached r k root p) (part : Slice p [0x48,0x8d,0xb2,0x00,0x30,0x00,0x00]) :
    Changed r k root (p+7) 6 (reg (stage r k) 2 + 0x3000) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h (p+7)
    (lea_r64_effect_step p 0x48 (by decide) 6 (.base 2 (.d32 0x3000)) (by decide) rfl rfl)
    (lea_r64_effect_exact p 0x48 (by decide) 6 (.base 2 (.d32 0x3000)) (by decide) rfl rfl)
    h.pc part rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem op5a8b (o : Ordinary r) (h : Reached r k root p) (part : Slice p [0x48,0x8d,0x88,0x00,0x30,0x00,0x00]) :
    Changed r k root (p+7) 1 (reg (stage r k) 0 + 0x3000) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h (p+7)
    (lea_r64_effect_step p 0x48 (by decide) 1 (.base 0 (.d32 0x3000)) (by decide) rfl rfl)
    (lea_r64_effect_exact p 0x48 (by decide) 1 (.base 0 (.d32 0x3000)) (by decide) rfl rfl)
    h.pc part rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem alignCheck (o : Ordinary r) (h : Reached r k root p) (part : Slice p [0x66,0x0f,0x1f,0x44,0x00,0x00]) :
    Retained r k root (p+6) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h (p+6)
    (nop_m_effect_step p [0x66] (by decide) (by decide) (.sib 0 (some 0) 0 (.d8 0)) (by decide) rfl rfl)
    (nop_m_effect_exact p [0x66] (by decide) (by decide) (.sib 0 (some 0) 0 (.d8 0)) (by decide) rfl rfl)
    h.pc part rfl rfl
  refine Fetched.keep step o (fun j => e.agrees.agree (.reg j) (by simp) rfl)

theorem alignCopy (o : Ordinary r) (h : Reached r k root p) (part : Slice p [0x0f,0x1f,0x80,0x00,0x00,0x00,0x00]) :
    Retained r k root (p+7) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h (p+7)
    (nop_m_effect_step p [] (by decide) (by decide) (.base 0 (.d32 0)) (by decide) rfl rfl)
    (nop_m_effect_exact p [] (by decide) (by decide) (.base 0 (.d32 0)) (by decide) rfl rfl)
    h.pc part rfl rfl
  refine Fetched.keep step o (fun j => e.agrees.agree (.reg j) (by simp) rfl)

end Transfer
end JobChannel.HTTPS.Agent.Low
