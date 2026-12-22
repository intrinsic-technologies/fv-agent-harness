import Harness.Proofs.PipeSyscallExecution
import X86Proofs.Instructions.Test.Generated.RR.Triple
import X86Proofs.Instructions.Test.Generated.R8.Triple
import X86Proofs.Instructions.Add.Generated.RR.Triple
import X86Proofs.Instructions.Setcc.Generated.R8.Triple
import X86Proofs.Instructions.Mov.Triple
import X86Proofs.Instructions.Cmp.Generated.RR.Triple
import X86Proofs.Instructions.Shr.Generated.R.Triple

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

structure Block (r : KernelRun) (k n : Nat) (root q : Word) (kill : List (BitVec 5)) : Prop where
  still : Still r k (k+n)
  dest : Reached r (k+n) root q
  kept : ∀ j, j ∉ kill → reg (stage r (k+n)) j = reg (stage r k) j

theorem testDx (o : Ordinary r) (h : Reached r k root p) (part : Slice p [0x48,0x85,0xd2]) :
    Retained r k root (p+3) ∧
      cc (stage r (k+1)) 4 = decide (reg (stage r k) 2 = 0) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h (p+3)
    (test_r64_r64_effect_step p 0x48 0xd2 (by decide) rfl)
    (test_r64_r64_effect_exact p 0x48 0xd2 (by decide) rfl)
    h.pc part rfl rfl
  have zero : (flags t).ZF = ((reg (stage r k) 2 &&& reg (stage r k) 2) == 0) := e.flags.2.2.2.1
  refine ⟨Fetched.keep step o (fun j => e.agrees.agree (.reg j) (by simp) rfl),?_⟩
  rw [(Fetched.result step o).next o]
  change cc t 4 = decide (reg (stage r k) 2 = 0)
  rw [cc,condHolds_4,zero,BitVec.and_self,Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_eq]

theorem carryByte (o : Ordinary r) (h : Reached r k root p) (part : Slice p [0x41,0x0f,0x92,0xc0]) :
    Changed r k root (p+4) 8 (mergeGPR 8 (if cc (stage r k) 2 then 1 else 0) (reg (stage r k) 8)) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h (p+4)
    (setcc_r8_rex_effect_step p 2 0x41 (by decide) 0xc0 rfl (cc (stage r k) 2))
    (setcc_r8_rex_effect_exact p 2 0x41 (by decide) 0xc0 rfl (cc (stage r k) 2))
    ⟨h.pc,rfl⟩ part rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 8,.rip]; simp; exact ne) rfl

theorem testCarry (o : Ordinary r) (h : Reached r k root p) (part : Slice p [0x45,0x84,0xc0]) :
    Retained r k root (p+3) ∧
      cc (stage r (k+1)) 4 = decide ((reg (stage r k) 8).setWidth 8 = 0) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h (p+3)
    (test_r8_r8_rex_effect_step p 0x45 0xc0 (by decide) rfl)
    (test_r8_r8_rex_effect_exact p 0x45 0xc0 (by decide) rfl)
    h.pc part rfl rfl
  have zero : (flags t).ZF = (((reg (stage r k) 8).setWidth 8 &&& (reg (stage r k) 8).setWidth 8) == 0) := e.flags.2.2.2.1
  refine ⟨Fetched.keep step o (fun j => e.agrees.agree (.reg j) (by simp) rfl),?_⟩
  rw [(Fetched.result step o).next o]
  change cc t 4 = decide ((reg (stage r k) 8).setWidth 8 = 0)
  rw [cc,condHolds_4,zero,BitVec.and_self,Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_eq]

end Transfer
end JobChannel.HTTPS.Agent.Low
