import X86Proofs.Instructions.Cmp.Generated.AccImm32.Triple
import X86Proofs.Instructions.Add.Generated.AccImm32.Triple
import Harness.Proofs.TableAccess
import Harness.Proofs.HybridBytes
import X86Proofs.Instructions.And.Generated.Imm32.Triple
import X86Proofs.Instructions.And.Generated.RR.Triple
import X86Proofs.Instructions.Or.Generated.RR.Triple
import X86Proofs.Instructions.Shl.Generated.R.Triple
import X86Proofs.Instructions.Shr.Generated.R.Triple
import X86Proofs.Instructions.Test.Generated.RR.Triple
import X86Proofs.Instructions.Test.Generated.Imm32.Triple
import X86Proofs.Instructions.Test.Generated.R8Imm8.Triple
import X86Proofs.Instructions.Test.Generated.AccImm8.Triple
import X86Proofs.Instructions.Not.Generated.R.Triple
import X86Proofs.Instructions.Cmp.Generated.Imm8.Triple
import X86Proofs.Instructions.Cmp.Generated.Imm32.Triple
import X86Proofs.Instructions.Cmp.Generated.RR.Triple
import X86Proofs.Instructions.Xor.Generated.RR.Triple
import X86Proofs.Instructions.Cmov.Generated.RR.Triple
import X86Proofs.Instructions.Imul.Generated.RRImm32.Triple
import X86Proofs.Instructions.Add.Generated.Imm32.Triple
import X86Proofs.Instructions.Add.Generated.RR.Triple
import X86Proofs.Instructions.Sub.Generated.RR.Triple
import X86Proofs.Instructions.Mov.Triple
import X86Proofs.Instructions.MovLoad.Triple
import X86Proofs.Instructions.Mov.Generated.R8.Triple
import X86Proofs.Instructions.Lea.Triple
import X86Proofs.Instructions.NopMem.Triple
import X86Proofs.Instructions.Setcc.Generated.R8.Triple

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

open Pipes Loop X86Proofs.VM HybridBytes
namespace Transfer

theorem op207d01 (o : Ordinary r) (h : Reached r k root 0x207d01) :
    Changed r k root 0x207d04 5 (reg (stage r k) 4) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207d04
    (mov_r64_r64_effect_step 0x207d01 0x48 0xe5 (by decide) rfl)
    (mov_r64_r64_effect_exact 0x207d01 0x48 0xe5 (by decide) rfl)
    h.pc b207d01 rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 5,.rip]; simp; exact ne) rfl

theorem op207d04 (o : Ordinary r) (h : Reached r k root 0x207d04) :
    Changed r k root 0x207d07 0 (reg (stage r k) 6) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207d07
    (mov_r64_r64_effect_step 0x207d04 0x48 0xf0 (by decide) rfl)
    (mov_r64_r64_effect_exact 0x207d04 0x48 0xf0 (by decide) rfl)
    h.pc b207d04 rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem op207d07 (o : Ordinary r) (h : Reached r k root 0x207d07) :
    Changed r k root 0x207d0b 0 (reg (stage r k) 0 >>> 32) ∧
    cc (stage r (k+1)) 4 = decide (reg (stage r k) 0 >>> 32 = 0) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207d0b
    (shr_r64_imm8_effect_step 0x207d07 0x48 0xe8 0x20 (by decide) rfl rfl)
    (shr_r64_imm8_effect_exact 0x207d07 0x48 0xe8 0x20 (by decide) rfl rfl)
    h.pc b207d07 rfl rfl
  have zero : (flags t).ZF = ((reg (stage r k) 0 >>> 32) == 0) := e.flags.2.2.2.1
  refine ⟨Fetched.change step o e.writes ?_,?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl
  rw [(Fetched.result step o).next o]
  change cc t 4 = decide (reg (stage r k) 0 >>> 32 = 0)
  rw [cc,condHolds_4,zero,Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_eq]

theorem op207d0b (o : Ordinary r) (h : Reached r k root 0x207d0b) :
    Changed r k root 0x207d0d 7 ((lo (stage r k) 7).setWidth 64) ∧
    flags (stage r (k+1)) = flags (stage r k) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207d0d
    (mov_r32_r32_effect_step 0x207d0b 0xff rfl)
    (mov_r32_r32_effect_exact 0x207d0b 0xff rfl)
    h.pc b207d0b rfl rfl
  refine ⟨Fetched.change step o e.writes ?_,?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl
  rw [(Fetched.result step o).next o]
  exact e.agrees.agree .flags (by change _ ∉ [Component.reg 7,.rip]; decide) rfl

theorem op207d13 (o : Ordinary r) (h : Reached r k root 0x207d13) :
    Changed r k root 0x207d1d 0 (0x104000000) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207d1d
    (mov_r64_imm64_effect_step 0x207d13 0x48 0xb8 (by decide) (by unfold MovImmOpcode; decide) 0x104000000)
    (mov_r64_imm64_effect_exact 0x207d13 0x48 0xb8 (by decide) (by unfold MovImmOpcode; decide) 0x104000000)
    h.pc b207d13 rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem op207d1d (o : Ordinary r) (h : Reached r k root 0x207d1d) :
    Retained r k root 0x207d20 ∧
    flags (stage r (k+1)) = cmpSpec (reg (stage r k) 2) (reg (stage r k) 0) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207d20
    (cmp_r64_r64_effect_step 0x207d1d 0x48 0xc2 (by decide) rfl)
    (cmp_r64_r64_effect_exact 0x207d1d 0x48 0xc2 (by decide) rfl)
    h.pc b207d1d rfl rfl
  refine ⟨Fetched.keep step o (fun j => e.agrees.agree (.reg j) (by simp) rfl),?_⟩
  rw [(Fetched.result step o).next o]
  change flags t = cmpSpec (reg (stage r k) 2) (reg (stage r k) 0)
  exact exactFlags e.flags

theorem op207d26 (o : Ordinary r) (h : Reached r k root 0x207d26)
    (rd : Backed (r.state k).cpu.external ((reg (stage r k) 7 <<< 3) + 0x20d120) 8) :
    Changed r k root 0x207d2e 0 (memLoad (r.state k).cpu.external ((reg (stage r k) 7 <<< 3) + 0x20d120) 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have rd := rd.busData
  obtain ⟨t,step,e⟩ := plain h 0x207d2e
    (mov_r64_m64_effect_step_data 0x207d26 0x48 (by decide) 0 (.abs (some 7) 3 0x20d120) (by decide) rfl rfl)
    (mov_r64_m64_effect_exact_data 0x207d26 0x48 (by decide) 0 (.abs (some 7) 3 0x20d120) (by decide) rfl rfl)
    ⟨h.pc,rd.limit,rd⟩ b207d26 rfl rfl
  have val : reg t 0 = memLoad (stage r k).external ((reg (stage r k) 7 <<< 3) + 0x20d120) 64 := e.writes
  rw [Backed.load (n := 64) rd,stage_ram] at val
  refine Fetched.change step o val ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem op207d2e (o : Ordinary r) (h : Reached r k root 0x207d2e) :
    Changed r k root 0x207d35 8 (reg (stage r k) 0 + 0x3000) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207d35
    (lea_r64_effect_step 0x207d2e 0x4c (by decide) 0 (.base 0 (.d32 0x3000)) (by decide) rfl rfl)
    (lea_r64_effect_exact 0x207d2e 0x4c (by decide) 0 (.base 0 (.d32 0x3000)) (by decide) rfl rfl)
    h.pc b207d2e rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 8,.rip]; simp; exact ne) rfl

theorem op207d35 (o : Ordinary r) (h : Reached r k root 0x207d35) :
    Changed r k root 0x207d38 9 (reg (stage r k) 8) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207d38
    (mov_r64_r64_effect_step 0x207d35 0x4d 0xc1 (by decide) rfl)
    (mov_r64_r64_effect_exact 0x207d35 0x4d 0xc1 (by decide) rfl)
    h.pc b207d35 rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 9,.rip]; simp; exact ne) rfl

theorem op207d38 (o : Ordinary r) (h : Reached r k root 0x207d38) :
    Changed r k root 0x207d3c 9 (reg (stage r k) 9 >>> 32) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207d3c
    (shr_r64_imm8_effect_step 0x207d38 0x49 0xe9 0x20 (by decide) rfl rfl)
    (shr_r64_imm8_effect_exact 0x207d38 0x49 0xe9 0x20 (by decide) rfl rfl)
    h.pc b207d38 rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 9,.flags,.rip]; simp; exact ne) rfl

theorem op207d3c (o : Ordinary r) (h : Reached r k root 0x207d3c) :
    Changed r k root 0x207d46 7 (0xffff800000003000) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207d46
    (mov_r64_imm64_effect_step 0x207d3c 0x48 0xbf (by decide) (by unfold MovImmOpcode; decide) 0xffff800000003000)
    (mov_r64_imm64_effect_exact 0x207d3c 0x48 0xbf (by decide) (by unfold MovImmOpcode; decide) 0xffff800000003000)
    h.pc b207d3c rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem op207d46 (o : Ordinary r) (h : Reached r k root 0x207d46) :
    Changed r k root 0x207d49 7 (reg (stage r k) 7 + reg (stage r k) 0) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207d49
    (add_r64_r64_effect_step 0x207d46 0x48 0xc7 (by decide) rfl)
    (add_r64_r64_effect_exact 0x207d46 0x48 0xc7 (by decide) rfl)
    h.pc b207d46 rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.flags,.rip]; simp; exact ne) rfl

theorem op207d49 (o : Ordinary r) (h : Reached r k root 0x207d49) :
    Retained r k root 0x207d4c ∧
    cc (stage r (k+1)) 4 = decide (reg (stage r k) 9 &&& reg (stage r k) 9 = 0) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207d4c
    (test_r64_r64_effect_step 0x207d49 0x4d 0xc9 (by decide) rfl)
    (test_r64_r64_effect_exact 0x207d49 0x4d 0xc9 (by decide) rfl)
    h.pc b207d49 rfl rfl
  have zero : (flags t).ZF = ((reg (stage r k) 9 &&& reg (stage r k) 9) == 0) := e.flags.2.2.2.1
  refine ⟨Fetched.keep step o (fun j => e.agrees.agree (.reg j) (by simp) rfl),?_⟩
  rw [(Fetched.result step o).next o]
  change cc t 4 = decide (reg (stage r k) 9 &&& reg (stage r k) 9 = 0)
  rw [cc,condHolds_4,zero,Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_eq]

theorem op207d4c (o : Ordinary r) (h : Reached r k root 0x207d4c) :
    Changed r k root 0x207d50 7 (if cc (stage r k) 4 then reg (stage r k) 8 else reg (stage r k) 7) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207d50
    (cmov_r64_r64_effect_step 0x207d4c 4 0x49 (by decide) 0xf8 rfl (cc (stage r k) 4))
    (cmov_r64_r64_effect_exact 0x207d4c 4 0x49 (by decide) 0xf8 rfl (cc (stage r k) 4))
    ⟨h.pc,rfl⟩ b207d4c rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem op207d50 (o : Ordinary r) (h : Reached r k root 0x207d50) :
    Changed r k root 0x207d52 0 (0) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207d52
    (xor_r32_r32_effect_step 0x207d50 0xc0 rfl)
    (xor_r32_r32_effect_exact 0x207d50 0xc0 rfl)
    h.pc b207d50 rfl rfl
  have val : reg t 0 = (lo (stage r k) 0 ^^^ lo (stage r k) 0).setWidth 64 := e.writes
  rw [BitVec.xor_self] at val
  refine Fetched.change step o val ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem op207d52 (o : Ordinary r) (h : Reached r k root 0x207d52) :
    Retained r k root 0x207d54 ∧
    cc (stage r (k+1)) 4 = decide (lo (stage r k) 1 &&& lo (stage r k) 1 = 0) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207d54
    (test_r32_r32_effect_step 0x207d52 0xc9 rfl)
    (test_r32_r32_effect_exact 0x207d52 0xc9 rfl)
    h.pc b207d52 rfl rfl
  have zero : (flags t).ZF = ((lo (stage r k) 1 &&& lo (stage r k) 1) == 0) := e.flags.2.2.2.1
  refine ⟨Fetched.keep step o (fun j => e.agrees.agree (.reg j) (by simp) rfl),?_⟩
  rw [(Fetched.result step o).next o]
  change cc t 4 = decide (lo (stage r k) 1 &&& lo (stage r k) 1 = 0)
  rw [cc,condHolds_4,zero,Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_eq]

theorem op207d54 (o : Ordinary r) (h : Reached r k root 0x207d54) :
    Changed r k root 0x207d57 1 (mergeGPR 8 (if cc (stage r k) 5 then 1 else 0) (reg (stage r k) 1)) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207d57
    (setcc_r8_effect_step 0x207d54 5 0xc1 rfl (by decide) (cc (stage r k) 5))
    (setcc_r8_effect_exact 0x207d54 5 0xc1 rfl (by decide) (cc (stage r k) 5))
    ⟨h.pc,rfl⟩ b207d54 rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem op207d57 (o : Ordinary r) (h : Reached r k root 0x207d57) :
    Changed r k root 0x207d5e 6 (reg (stage r k) 6 &&& 0xfffffffffffff000) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207d5e
    (and_r64_imm32_effect_step 0x207d57 0x48 0xe6 0xfffff000 (by decide) rfl rfl)
    (and_r64_imm32_effect_exact 0x207d57 0x48 0xe6 0xfffff000 (by decide) rfl rfl)
    h.pc b207d57 rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.flags,.rip]; simp; exact ne) rfl

theorem op207d5e (o : Ordinary r) (h : Reached r k root 0x207d5e) :
    Retained r k root 0x207d61 ∧
    flags (stage r (k+1)) = cmpSpec (reg (stage r k) 6) (reg (stage r k) 2) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207d61
    (cmp_r64_r64_effect_step 0x207d5e 0x48 0xd6 (by decide) rfl)
    (cmp_r64_r64_effect_exact 0x207d5e 0x48 0xd6 (by decide) rfl)
    h.pc b207d5e rfl rfl
  refine ⟨Fetched.keep step o (fun j => e.agrees.agree (.reg j) (by simp) rfl),?_⟩
  rw [(Fetched.result step o).next o]
  change flags t = cmpSpec (reg (stage r k) 6) (reg (stage r k) 2)
  exact exactFlags e.flags

theorem op207d67 (o : Ordinary r) (h : Reached r k root 0x207d67) :
    Changed r k root 0x207d69 0 (mergeGPR 8 ((reg (stage r k) 1).setWidth 8) (reg (stage r k) 0)) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207d69
    (mov_r8_r8_effect_step 0x207d67 0xc8 rfl (by decide) (by decide))
    (mov_r8_r8_effect_exact 0x207d67 0xc8 rfl (by decide) (by decide))
    h.pc b207d67 rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem op207d69 (o : Ordinary r) (h : Reached r k root 0x207d69) :
    Changed r k root 0x207d71 1 ((reg (stage r k) 0 <<< 1) + 0x5) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207d71
    (lea_r64_effect_step 0x207d69 0x48 (by decide) 1 (.abs (some 0) 1 0x5) (by decide) rfl rfl)
    (lea_r64_effect_exact 0x207d69 0x48 (by decide) 1 (.abs (some 0) 1 0x5) (by decide) rfl rfl)
    h.pc b207d69 rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem op207d71 (o : Ordinary r) (h : Reached r k root 0x207d71) :
    Changed r k root 0x207d7b 8 (0xffffffff00000000) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207d7b
    (mov_r64_imm64_effect_step 0x207d71 0x49 0xb8 (by decide) (by unfold MovImmOpcode; decide) 0xffffffff00000000)
    (mov_r64_imm64_effect_exact 0x207d71 0x49 0xb8 (by decide) (by unfold MovImmOpcode; decide) 0xffffffff00000000)
    h.pc b207d71 rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 8,.rip]; simp; exact ne) rfl

theorem op207d7b (o : Ordinary r) (h : Reached r k root 0x207d7b) :
    Changed r k root 0x207d7d 0 (0) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207d7d
    (xor_r32_r32_effect_step 0x207d7b 0xc0 rfl)
    (xor_r32_r32_effect_exact 0x207d7b 0xc0 rfl)
    h.pc b207d7b rfl rfl
  have val : reg t 0 = (lo (stage r k) 0 ^^^ lo (stage r k) 0).setWidth 64 := e.writes
  rw [BitVec.xor_self] at val
  refine Fetched.change step o val ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem op207d7d (o : Ordinary r) (h : Reached r k root 0x207d7d) :
    Retained r k root 0x207d80 := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207d80
    (nop_m_effect_step 0x207d7d [] (by decide) (by decide) (.base 0 .none) (by decide) rfl rfl)
    (nop_m_effect_exact 0x207d7d [] (by decide) (by decide) (.base 0 .none) (by decide) rfl rfl)
    h.pc b207d7d rfl rfl
  exact Fetched.keep step o (fun j => e.agrees.agree (.reg j) (by simp) rfl)

theorem op207d80 (o : Ordinary r) (h : Reached r k root 0x207d80) :
    Changed r k root 0x207d84 9 (reg (stage r k) 6 + (reg (stage r k) 8 <<< 0) + 0x0) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207d84
    (lea_r64_effect_step 0x207d80 0x4e (by decide) 1 (.sib 6 (some 8) 0 .none) (by decide) rfl rfl)
    (lea_r64_effect_exact 0x207d80 0x4e (by decide) 1 (.sib 6 (some 8) 0 .none) (by decide) rfl rfl)
    h.pc b207d80 rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 9,.rip]; simp; exact ne) rfl

theorem op207d84 (o : Ordinary r) (h : Reached r k root 0x207d84) :
    Changed r k root 0x207d88 9 (reg (stage r k) 9 >>> 9) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207d88
    (shr_r64_imm8_effect_step 0x207d84 0x49 0xe9 0x9 (by decide) rfl rfl)
    (shr_r64_imm8_effect_exact 0x207d84 0x49 0xe9 0x9 (by decide) rfl rfl)
    h.pc b207d84 rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 9,.flags,.rip]; simp; exact ne) rfl

theorem op207d88 (o : Ordinary r) (h : Reached r k root 0x207d88)
    (rd : Backed (r.state k).cpu.external (reg (stage r k) 7 + (reg (stage r k) 9 <<< 0) + 0x0) 4) :
    Changed r k root 0x207d8c 9 ((memLoad (r.state k).cpu.external (reg (stage r k) 7 + (reg (stage r k) 9 <<< 0) + 0x0) 32).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have rd := rd.busData
  obtain ⟨t,step,e⟩ := plain h 0x207d8c
    (mov_r32_m32_effect_step_data 0x207d88 0x46 (by decide) 1 (.sib 7 (some 9) 0 .none) (by decide) rfl rfl)
    (mov_r32_m32_effect_exact_data 0x207d88 0x46 (by decide) 1 (.sib 7 (some 9) 0 .none) (by decide) rfl rfl)
    ⟨h.pc,rd.limit,rd⟩ b207d88 rfl rfl
  have val : reg t 9 = (memLoad (stage r k).external (reg (stage r k) 7 + (reg (stage r k) 9 <<< 0) + 0x0) 32).setWidth 64 := e.writes
  rw [Backed.load (n := 32) rd,stage_ram] at val
  refine Fetched.change step o val ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 9,.rip]; simp; exact ne) rfl

theorem op207d8c (o : Ordinary r) (h : Reached r k root 0x207d8c) :
    Changed r k root 0x207d8f 9 ((~~~(lo (stage r k) 9)).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207d8f
    (not_r32_rex_effect_step 0x207d8c 0x41 0xd1 (by decide) rfl rfl)
    (not_r32_rex_effect_exact 0x207d8c 0x41 0xd1 (by decide) rfl rfl)
    h.pc b207d8c rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 9,.rip]; simp; exact ne) rfl

theorem op207d8f (o : Ordinary r) (h : Reached r k root 0x207d8f) :
    Retained r k root 0x207d92 ∧
    cc (stage r (k+1)) 4 = decide (lo (stage r k) 1 &&& lo (stage r k) 9 = 0) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207d92
    (test_r32_r32_rex_effect_step 0x207d8f 0x44 0xc9 (by decide) rfl)
    (test_r32_r32_rex_effect_exact 0x207d8f 0x44 0xc9 (by decide) rfl)
    h.pc b207d8f rfl rfl
  have zero : (flags t).ZF = ((lo (stage r k) 1 &&& lo (stage r k) 9) == 0) := e.flags.2.2.2.1
  refine ⟨Fetched.keep step o (fun j => e.agrees.agree (.reg j) (by simp) rfl),?_⟩
  rw [(Fetched.result step o).next o]
  change cc t 4 = decide (lo (stage r k) 1 &&& lo (stage r k) 9 = 0)
  rw [cc,condHolds_4,zero,Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_eq]

theorem op207d98 (o : Ordinary r) (h : Reached r k root 0x207d98) :
    Changed r k root 0x207d9f 6 (reg (stage r k) 6 + 0x1000) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207d9f
    (add_r64_imm32_effect_step 0x207d98 0x48 0xc6 0x1000 (by decide) rfl rfl)
    (add_r64_imm32_effect_exact 0x207d98 0x48 0xc6 0x1000 (by decide) rfl rfl)
    h.pc b207d98 rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.flags,.rip]; simp; exact ne) rfl

theorem op207d9f (o : Ordinary r) (h : Reached r k root 0x207d9f) :
    Retained r k root 0x207da2 ∧
    flags (stage r (k+1)) = cmpSpec (reg (stage r k) 6) (reg (stage r k) 2) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207da2
    (cmp_r64_r64_effect_step 0x207d9f 0x48 0xd6 (by decide) rfl)
    (cmp_r64_r64_effect_exact 0x207d9f 0x48 0xd6 (by decide) rfl)
    h.pc b207d9f rfl rfl
  refine ⟨Fetched.keep step o (fun j => e.agrees.agree (.reg j) (by simp) rfl),?_⟩
  rw [(Fetched.result step o).next o]
  change flags t = cmpSpec (reg (stage r k) 6) (reg (stage r k) 2)
  exact exactFlags e.flags

theorem op207da9 (o : Ordinary r) (h : Reached r k root 0x207da9) :
    Changed r k root 0x207db3 8 (0x200000000) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207db3
    (mov_r64_imm64_effect_step 0x207da9 0x49 0xb8 (by decide) (by unfold MovImmOpcode; decide) 0x200000000)
    (mov_r64_imm64_effect_exact 0x207da9 0x49 0xb8 (by decide) (by unfold MovImmOpcode; decide) 0x200000000)
    h.pc b207da9 rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 8,.rip]; simp; exact ne) rfl

theorem op207db3 (o : Ordinary r) (h : Reached r k root 0x207db3)
    (rd : Backed (r.state k).cpu.external ((reg (stage r k) 7 <<< 3) + 0x20d0a0) 8) :
    Changed r k root 0x207dbb 0 (memLoad (r.state k).cpu.external ((reg (stage r k) 7 <<< 3) + 0x20d0a0) 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have rd := rd.busData
  obtain ⟨t,step,e⟩ := plain h 0x207dbb
    (mov_r64_m64_effect_step_data 0x207db3 0x48 (by decide) 0 (.abs (some 7) 3 0x20d0a0) (by decide) rfl rfl)
    (mov_r64_m64_effect_exact_data 0x207db3 0x48 (by decide) 0 (.abs (some 7) 3 0x20d0a0) (by decide) rfl rfl)
    ⟨h.pc,rd.limit,rd⟩ b207db3 rfl rfl
  have val : reg t 0 = memLoad (stage r k).external ((reg (stage r k) 7 <<< 3) + 0x20d0a0) 64 := e.writes
  rw [Backed.load (n := 64) rd,stage_ram] at val
  refine Fetched.change step o val ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem op207dbb (o : Ordinary r) (h : Reached r k root 0x207dbb) :
    Changed r k root 0x207dbe 9 (reg (stage r k) 8) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207dbe
    (mov_r64_r64_effect_step 0x207dbb 0x4d 0xc1 (by decide) rfl)
    (mov_r64_r64_effect_exact 0x207dbb 0x4d 0xc1 (by decide) rfl)
    h.pc b207dbb rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 9,.rip]; simp; exact ne) rfl

theorem op207dbe (o : Ordinary r) (h : Reached r k root 0x207dbe) :
    Retained r k root 0x207dc4 ∧
    flags (stage r (k+1)) = cmpSpec (reg (stage r k) 0) 0x4000001 := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207dc4
    (cmp_rax_imm32_effect_step 0x207dbe 0x48 0x4000001 (by decide))
    (cmp_rax_imm32_effect_exact 0x207dbe 0x48 0x4000001 (by decide))
    h.pc b207dbe rfl rfl
  refine ⟨Fetched.keep step o (fun j => e.agrees.agree (.reg j) (by simp) rfl),?_⟩
  rw [(Fetched.result step o).next o]
  change flags t = cmpSpec (reg (stage r k) 0) 0x4000001
  exact exactFlags e.flags

theorem op207dc6 (o : Ordinary r) (h : Reached r k root 0x207dc6) :
    Changed r k root 0x207dcc 0 (reg (stage r k) 0 + 0xfffffffffc000000) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207dcc
    (add_rax_imm32_effect_step 0x207dc6 0x48 0xfc000000 (by decide))
    (add_rax_imm32_effect_exact 0x207dc6 0x48 0xfc000000 (by decide))
    h.pc b207dc6 rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem op207dcc (o : Ordinary r) (h : Reached r k root 0x207dcc) :
    Changed r k root 0x207dd0 0 (reg (stage r k) 0 >>> 21) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207dd0
    (shr_r64_imm8_effect_step 0x207dcc 0x48 0xe8 0x15 (by decide) rfl rfl)
    (shr_r64_imm8_effect_exact 0x207dcc 0x48 0xe8 0x15 (by decide) rfl rfl)
    h.pc b207dcc rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem op207dd0 (o : Ordinary r) (h : Reached r k root 0x207dd0) :
    Retained r k root 0x207dd6 ∧
    flags (stage r (k+1)) = cmpSpec (reg (stage r k) 0) 0x4000 := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207dd6
    (cmp_rax_imm32_effect_step 0x207dd0 0x48 0x4000 (by decide))
    (cmp_rax_imm32_effect_exact 0x207dd0 0x48 0x4000 (by decide))
    h.pc b207dd0 rfl rfl
  refine ⟨Fetched.keep step o (fun j => e.agrees.agree (.reg j) (by simp) rfl),?_⟩
  rw [(Fetched.result step o).next o]
  change flags t = cmpSpec (reg (stage r k) 0) 0x4000
  exact exactFlags e.flags

theorem op207dd6 (o : Ordinary r) (h : Reached r k root 0x207dd6) :
    Changed r k root 0x207ddc 9 (0x4000) ∧
    flags (stage r (k+1)) = flags (stage r k) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207ddc
    (mov_r32_imm32_rex_effect_step 0x207dd6 0x41 0xb9 (by decide) (by unfold MovImmOpcode; decide) 0x4000)
    (mov_r32_imm32_rex_effect_exact 0x207dd6 0x41 0xb9 (by decide) (by unfold MovImmOpcode; decide) 0x4000)
    h.pc b207dd6 rfl rfl
  refine ⟨Fetched.change step o e.writes ?_,?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 9,.rip]; simp; exact ne) rfl
  rw [(Fetched.result step o).next o]
  exact e.agrees.agree .flags (by change _ ∉ [Component.reg 9,.rip]; decide) rfl

theorem op207ddc (o : Ordinary r) (h : Reached r k root 0x207ddc) :
    Changed r k root 0x207de0 9 (if cc (stage r k) 2 then reg (stage r k) 0 else reg (stage r k) 9) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207de0
    (cmov_r64_r64_effect_step 0x207ddc 2 0x4c (by decide) 0xc8 rfl (cc (stage r k) 2))
    (cmov_r64_r64_effect_exact 0x207ddc 2 0x4c (by decide) 0xc8 rfl (cc (stage r k) 2))
    ⟨h.pc,rfl⟩ b207ddc rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 9,.rip]; simp; exact ne) rfl

theorem op207de0 (o : Ordinary r) (h : Reached r k root 0x207de0) :
    Changed r k root 0x207de4 9 (reg (stage r k) 9 <<< 21) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207de4
    (shl_r64_imm8_effect_step 0x207de0 0x49 0xe1 0x15 (by decide) rfl rfl)
    (shl_r64_imm8_effect_exact 0x207de0 0x49 0xe1 0x15 (by decide) rfl rfl)
    h.pc b207de0 rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 9,.flags,.rip]; simp; exact ne) rfl

theorem op207de4 (o : Ordinary r) (h : Reached r k root 0x207de4) :
    Changed r k root 0x207de7 9 (reg (stage r k) 9 + reg (stage r k) 8) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207de7
    (add_r64_r64_effect_step 0x207de4 0x4d 0xc1 (by decide) rfl)
    (add_r64_r64_effect_exact 0x207de4 0x4d 0xc1 (by decide) rfl)
    h.pc b207de4 rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 9,.flags,.rip]; simp; exact ne) rfl

theorem op207de7 (o : Ordinary r) (h : Reached r k root 0x207de7) :
    Changed r k root 0x207dee 0 (0xfffffffffffffff2) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207dee
    (mov_r64_imm32_effect_step 0x207de7 0x48 0xc0 (by decide) rfl rfl 0xfffffff2)
    (mov_r64_imm32_effect_exact 0x207de7 0x48 0xc0 (by decide) rfl rfl 0xfffffff2)
    h.pc b207de7 rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem op207dee (o : Ordinary r) (h : Reached r k root 0x207dee) :
    Retained r k root 0x207df1 ∧
    flags (stage r (k+1)) = cmpSpec (reg (stage r k) 6) (reg (stage r k) 8) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207df1
    (cmp_r64_r64_effect_step 0x207dee 0x4c 0xc6 (by decide) rfl)
    (cmp_r64_r64_effect_exact 0x207dee 0x4c 0xc6 (by decide) rfl)
    h.pc b207dee rfl rfl
  refine ⟨Fetched.keep step o (fun j => e.agrees.agree (.reg j) (by simp) rfl),?_⟩
  rw [(Fetched.result step o).next o]
  change flags t = cmpSpec (reg (stage r k) 6) (reg (stage r k) 8)
  exact exactFlags e.flags

theorem op207df7 (o : Ordinary r) (h : Reached r k root 0x207df7) :
    Retained r k root 0x207dfa ∧
    flags (stage r (k+1)) = cmpSpec (reg (stage r k) 9) (reg (stage r k) 2) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207dfa
    (cmp_r64_r64_effect_step 0x207df7 0x49 0xd1 (by decide) rfl)
    (cmp_r64_r64_effect_exact 0x207df7 0x49 0xd1 (by decide) rfl)
    h.pc b207df7 rfl rfl
  refine ⟨Fetched.keep step o (fun j => e.agrees.agree (.reg j) (by simp) rfl),?_⟩
  rw [(Fetched.result step o).next o]
  change flags t = cmpSpec (reg (stage r k) 9) (reg (stage r k) 2)
  exact exactFlags e.flags

theorem op207e00 (o : Ordinary r) (h : Reached r k root 0x207e00)
    (rd : Backed (r.state k).cpu.external ((reg (stage r k) 7 <<< 3) + 0x20d120) 8) :
    Changed r k root 0x207e08 7 (memLoad (r.state k).cpu.external ((reg (stage r k) 7 <<< 3) + 0x20d120) 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have rd := rd.busData
  obtain ⟨t,step,e⟩ := plain h 0x207e08
    (mov_r64_m64_effect_step_data 0x207e00 0x48 (by decide) 7 (.abs (some 7) 3 0x20d120) (by decide) rfl rfl)
    (mov_r64_m64_effect_exact_data 0x207e00 0x48 (by decide) 7 (.abs (some 7) 3 0x20d120) (by decide) rfl rfl)
    ⟨h.pc,rd.limit,rd⟩ b207e00 rfl rfl
  have val : reg t 7 = memLoad (stage r k).external ((reg (stage r k) 7 <<< 3) + 0x20d120) 64 := e.writes
  rw [Backed.load (n := 64) rd,stage_ram] at val
  refine Fetched.change step o val ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem op207e08 (o : Ordinary r) (h : Reached r k root 0x207e08) :
    Changed r k root 0x207e0f 8 (reg (stage r k) 7 + 0x23000) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207e0f
    (lea_r64_effect_step 0x207e08 0x4c (by decide) 0 (.base 7 (.d32 0x23000)) (by decide) rfl rfl)
    (lea_r64_effect_exact 0x207e08 0x4c (by decide) 0 (.base 7 (.d32 0x23000)) (by decide) rfl rfl)
    h.pc b207e08 rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 8,.rip]; simp; exact ne) rfl

theorem op207e0f (o : Ordinary r) (h : Reached r k root 0x207e0f) :
    Changed r k root 0x207e12 9 (reg (stage r k) 8) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207e12
    (mov_r64_r64_effect_step 0x207e0f 0x4d 0xc1 (by decide) rfl)
    (mov_r64_r64_effect_exact 0x207e0f 0x4d 0xc1 (by decide) rfl)
    h.pc b207e0f rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 9,.rip]; simp; exact ne) rfl

theorem op207e12 (o : Ordinary r) (h : Reached r k root 0x207e12) :
    Changed r k root 0x207e16 9 (reg (stage r k) 9 >>> 32) ∧
    cc (stage r (k+1)) 4 = decide (reg (stage r k) 9 >>> 32 = 0) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207e16
    (shr_r64_imm8_effect_step 0x207e12 0x49 0xe9 0x20 (by decide) rfl rfl)
    (shr_r64_imm8_effect_exact 0x207e12 0x49 0xe9 0x20 (by decide) rfl rfl)
    h.pc b207e12 rfl rfl
  have zero : (flags t).ZF = ((reg (stage r k) 9 >>> 32) == 0) := e.flags.2.2.2.1
  refine ⟨Fetched.change step o e.writes ?_,?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 9,.flags,.rip]; simp; exact ne) rfl
  rw [(Fetched.result step o).next o]
  change cc t 4 = decide (reg (stage r k) 9 >>> 32 = 0)
  rw [cc,condHolds_4,zero,Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_eq]

theorem op207e16 (o : Ordinary r) (h : Reached r k root 0x207e16) :
    Changed r k root 0x207e20 9 (0xffff800000003000) ∧
    flags (stage r (k+1)) = flags (stage r k) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207e20
    (mov_r64_imm64_effect_step 0x207e16 0x49 0xb9 (by decide) (by unfold MovImmOpcode; decide) 0xffff800000003000)
    (mov_r64_imm64_effect_exact 0x207e16 0x49 0xb9 (by decide) (by unfold MovImmOpcode; decide) 0xffff800000003000)
    h.pc b207e16 rfl rfl
  refine ⟨Fetched.change step o e.writes ?_,?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 9,.rip]; simp; exact ne) rfl
  rw [(Fetched.result step o).next o]
  exact e.agrees.agree .flags (by change _ ∉ [Component.reg 9,.rip]; decide) rfl

theorem op207e20 (o : Ordinary r) (h : Reached r k root 0x207e20) :
    Changed r k root 0x207e28 7 (reg (stage r k) 7 + (reg (stage r k) 9 <<< 0) + 0x20000) ∧
    flags (stage r (k+1)) = flags (stage r k) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207e28
    (lea_r64_effect_step 0x207e20 0x4a (by decide) 7 (.sib 7 (some 9) 0 (.d32 0x20000)) (by decide) rfl rfl)
    (lea_r64_effect_exact 0x207e20 0x4a (by decide) 7 (.sib 7 (some 9) 0 (.d32 0x20000)) (by decide) rfl rfl)
    h.pc b207e20 rfl rfl
  refine ⟨Fetched.change step o e.writes ?_,?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl
  rw [(Fetched.result step o).next o]
  exact e.agrees.agree .flags (by change _ ∉ [Component.reg 7,.rip]; decide) rfl

theorem op207e28 (o : Ordinary r) (h : Reached r k root 0x207e28) :
    Changed r k root 0x207e2c 7 (if cc (stage r k) 4 then reg (stage r k) 8 else reg (stage r k) 7) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207e2c
    (cmov_r64_r64_effect_step 0x207e28 4 0x49 (by decide) 0xf8 rfl (cc (stage r k) 4))
    (cmov_r64_r64_effect_exact 0x207e28 4 0x49 (by decide) 0xf8 rfl (cc (stage r k) 4))
    ⟨h.pc,rfl⟩ b207e28 rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem op207e2c (o : Ordinary r) (h : Reached r k root 0x207e2c) :
    Changed r k root 0x207e2f 8 (0) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207e2f
    (xor_r32_r32_rex_effect_step 0x207e2c 0x45 0xc0 (by decide) rfl)
    (xor_r32_r32_rex_effect_exact 0x207e2c 0x45 0xc0 (by decide) rfl)
    h.pc b207e2c rfl rfl
  have val : reg t 8 = (lo (stage r k) 8 ^^^ lo (stage r k) 8).setWidth 64 := e.writes
  rw [BitVec.xor_self] at val
  refine Fetched.change step o val ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 8,.flags,.rip]; simp; exact ne) rfl

theorem op207e2f (o : Ordinary r) (h : Reached r k root 0x207e2f) :
    Retained r k root 0x207e31 ∧
    cc (stage r (k+1)) 4 = decide (lo (stage r k) 1 &&& lo (stage r k) 1 = 0) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207e31
    (test_r32_r32_effect_step 0x207e2f 0xc9 rfl)
    (test_r32_r32_effect_exact 0x207e2f 0xc9 rfl)
    h.pc b207e2f rfl rfl
  have zero : (flags t).ZF = ((lo (stage r k) 1 &&& lo (stage r k) 1) == 0) := e.flags.2.2.2.1
  refine ⟨Fetched.keep step o (fun j => e.agrees.agree (.reg j) (by simp) rfl),?_⟩
  rw [(Fetched.result step o).next o]
  change cc t 4 = decide (lo (stage r k) 1 &&& lo (stage r k) 1 = 0)
  rw [cc,condHolds_4,zero,Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_eq]

theorem op207e31 (o : Ordinary r) (h : Reached r k root 0x207e31) :
    Changed r k root 0x207e34 1 (mergeGPR 8 (if cc (stage r k) 5 then 1 else 0) (reg (stage r k) 1)) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207e34
    (setcc_r8_effect_step 0x207e31 5 0xc1 rfl (by decide) (cc (stage r k) 5))
    (setcc_r8_effect_exact 0x207e31 5 0xc1 rfl (by decide) (cc (stage r k) 5))
    ⟨h.pc,rfl⟩ b207e31 rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem op207e34 (o : Ordinary r) (h : Reached r k root 0x207e34) :
    Changed r k root 0x207e3b 6 (reg (stage r k) 6 &&& 0xffffffffffe00000) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207e3b
    (and_r64_imm32_effect_step 0x207e34 0x48 0xe6 0xffe00000 (by decide) rfl rfl)
    (and_r64_imm32_effect_exact 0x207e34 0x48 0xe6 0xffe00000 (by decide) rfl rfl)
    h.pc b207e34 rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.flags,.rip]; simp; exact ne) rfl

theorem op207e3b (o : Ordinary r) (h : Reached r k root 0x207e3b) :
    Retained r k root 0x207e3e ∧
    flags (stage r (k+1)) = cmpSpec (reg (stage r k) 6) (reg (stage r k) 2) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207e3e
    (cmp_r64_r64_effect_step 0x207e3b 0x48 0xd6 (by decide) rfl)
    (cmp_r64_r64_effect_exact 0x207e3b 0x48 0xd6 (by decide) rfl)
    h.pc b207e3b rfl rfl
  refine ⟨Fetched.keep step o (fun j => e.agrees.agree (.reg j) (by simp) rfl),?_⟩
  rw [(Fetched.result step o).next o]
  change flags t = cmpSpec (reg (stage r k) 6) (reg (stage r k) 2)
  exact exactFlags e.flags

theorem op207e40 (o : Ordinary r) (h : Reached r k root 0x207e40) :
    Changed r k root 0x207e43 8 (mergeGPR 8 ((reg (stage r k) 1).setWidth 8) (reg (stage r k) 8)) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207e43
    (mov_r8_r8_rex_effect_step 0x207e40 0x41 (by decide) 0xc8 rfl)
    (mov_r8_r8_rex_effect_exact 0x207e40 0x41 (by decide) 0xc8 rfl)
    h.pc b207e40 rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 8,.rip]; simp; exact ne) rfl

theorem op207e43 (o : Ordinary r) (h : Reached r k root 0x207e43) :
    Changed r k root 0x207e4b 1 ((reg (stage r k) 8 <<< 1) + 0x85) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207e4b
    (lea_r64_effect_step 0x207e43 0x4a (by decide) 1 (.abs (some 8) 1 0x85) (by decide) rfl rfl)
    (lea_r64_effect_exact 0x207e43 0x4a (by decide) 1 (.abs (some 8) 1 0x85) (by decide) rfl rfl)
    h.pc b207e43 rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem op207e4b (o : Ordinary r) (h : Reached r k root 0x207e4b) :
    Changed r k root 0x207e55 8 (0xfffffffe00000000) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207e55
    (mov_r64_imm64_effect_step 0x207e4b 0x49 0xb8 (by decide) (by unfold MovImmOpcode; decide) 0xfffffffe00000000)
    (mov_r64_imm64_effect_exact 0x207e4b 0x49 0xb8 (by decide) (by unfold MovImmOpcode; decide) 0xfffffffe00000000)
    h.pc b207e4b rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 8,.rip]; simp; exact ne) rfl

theorem op207e55 (o : Ordinary r) (h : Reached r k root 0x207e55) :
    Retained r k root 0x207e60 := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207e60
    (nop_m_effect_step 0x207e55 [0x66,0x66,0x2e] (by decide) (by decide) (.sib 0 (some 0) 0 (.d32 0)) (by decide) rfl rfl)
    (nop_m_effect_exact 0x207e55 [0x66,0x66,0x2e] (by decide) (by decide) (.sib 0 (some 0) 0 (.d32 0)) (by decide) rfl rfl)
    h.pc b207e55 rfl rfl
  exact Fetched.keep step o (fun j => e.agrees.agree (.reg j) (by simp) rfl)

theorem op207e60 (o : Ordinary r) (h : Reached r k root 0x207e60) :
    Changed r k root 0x207e64 9 (reg (stage r k) 6 + (reg (stage r k) 8 <<< 0) + 0x0) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207e64
    (lea_r64_effect_step 0x207e60 0x4e (by decide) 1 (.sib 6 (some 8) 0 .none) (by decide) rfl rfl)
    (lea_r64_effect_exact 0x207e60 0x4e (by decide) 1 (.sib 6 (some 8) 0 .none) (by decide) rfl rfl)
    h.pc b207e60 rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 9,.rip]; simp; exact ne) rfl

theorem op207e64 (o : Ordinary r) (h : Reached r k root 0x207e64) :
    Changed r k root 0x207e68 9 (reg (stage r k) 9 >>> 18) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207e68
    (shr_r64_imm8_effect_step 0x207e64 0x49 0xe9 0x12 (by decide) rfl rfl)
    (shr_r64_imm8_effect_exact 0x207e64 0x49 0xe9 0x12 (by decide) rfl rfl)
    h.pc b207e64 rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 9,.flags,.rip]; simp; exact ne) rfl

theorem op207e68 (o : Ordinary r) (h : Reached r k root 0x207e68)
    (rd : Backed (r.state k).cpu.external (reg (stage r k) 7 + (reg (stage r k) 9 <<< 0) + 0x0) 4) :
    Changed r k root 0x207e6c 9 ((memLoad (r.state k).cpu.external (reg (stage r k) 7 + (reg (stage r k) 9 <<< 0) + 0x0) 32).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have rd := rd.busData
  obtain ⟨t,step,e⟩ := plain h 0x207e6c
    (mov_r32_m32_effect_step_data 0x207e68 0x46 (by decide) 1 (.sib 7 (some 9) 0 .none) (by decide) rfl rfl)
    (mov_r32_m32_effect_exact_data 0x207e68 0x46 (by decide) 1 (.sib 7 (some 9) 0 .none) (by decide) rfl rfl)
    ⟨h.pc,rd.limit,rd⟩ b207e68 rfl rfl
  have val : reg t 9 = (memLoad (stage r k).external (reg (stage r k) 7 + (reg (stage r k) 9 <<< 0) + 0x0) 32).setWidth 64 := e.writes
  rw [Backed.load (n := 32) rd,stage_ram] at val
  refine Fetched.change step o val ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 9,.rip]; simp; exact ne) rfl

theorem op207e6c (o : Ordinary r) (h : Reached r k root 0x207e6c) :
    Changed r k root 0x207e6f 9 ((~~~(lo (stage r k) 9)).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207e6f
    (not_r32_rex_effect_step 0x207e6c 0x41 0xd1 (by decide) rfl rfl)
    (not_r32_rex_effect_exact 0x207e6c 0x41 0xd1 (by decide) rfl rfl)
    h.pc b207e6c rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 9,.rip]; simp; exact ne) rfl

theorem op207e6f (o : Ordinary r) (h : Reached r k root 0x207e6f) :
    Retained r k root 0x207e72 ∧
    cc (stage r (k+1)) 4 = decide (lo (stage r k) 1 &&& lo (stage r k) 9 = 0) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207e72
    (test_r32_r32_rex_effect_step 0x207e6f 0x44 0xc9 (by decide) rfl)
    (test_r32_r32_rex_effect_exact 0x207e6f 0x44 0xc9 (by decide) rfl)
    h.pc b207e6f rfl rfl
  have zero : (flags t).ZF = ((lo (stage r k) 1 &&& lo (stage r k) 9) == 0) := e.flags.2.2.2.1
  refine ⟨Fetched.keep step o (fun j => e.agrees.agree (.reg j) (by simp) rfl),?_⟩
  rw [(Fetched.result step o).next o]
  change cc t 4 = decide (lo (stage r k) 1 &&& lo (stage r k) 9 = 0)
  rw [cc,condHolds_4,zero,Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_eq]

theorem op207e74 (o : Ordinary r) (h : Reached r k root 0x207e74) :
    Changed r k root 0x207e7b 6 (reg (stage r k) 6 + 0x200000) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207e7b
    (add_r64_imm32_effect_step 0x207e74 0x48 0xc6 0x200000 (by decide) rfl rfl)
    (add_r64_imm32_effect_exact 0x207e74 0x48 0xc6 0x200000 (by decide) rfl rfl)
    h.pc b207e74 rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.flags,.rip]; simp; exact ne) rfl

theorem op207e7b (o : Ordinary r) (h : Reached r k root 0x207e7b) :
    Retained r k root 0x207e7e ∧
    flags (stage r (k+1)) = cmpSpec (reg (stage r k) 6) (reg (stage r k) 2) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207e7e
    (cmp_r64_r64_effect_step 0x207e7b 0x48 0xd6 (by decide) rfl)
    (cmp_r64_r64_effect_exact 0x207e7b 0x48 0xd6 (by decide) rfl)
    h.pc b207e7b rfl rfl
  refine ⟨Fetched.keep step o (fun j => e.agrees.agree (.reg j) (by simp) rfl),?_⟩
  rw [(Fetched.result step o).next o]
  change flags t = cmpSpec (reg (stage r k) 6) (reg (stage r k) 2)
  exact exactFlags e.flags

theorem op207e80 (o : Ordinary r) (h : Reached r k root 0x207e80) :
    Changed r k root 0x207e82 0 (0) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207e82
    (xor_r32_r32_effect_step 0x207e80 0xc0 rfl)
    (xor_r32_r32_effect_exact 0x207e80 0xc0 rfl)
    h.pc b207e80 rfl rfl
  have val : reg t 0 = (lo (stage r k) 0 ^^^ lo (stage r k) 0).setWidth 64 := e.writes
  rw [BitVec.xor_self] at val
  refine Fetched.change step o val ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem op207e86 (o : Ordinary r) (h : Reached r k root 0x207e86) :
    Changed r k root 0x207e8d 0 (0xfffffffffffffff2) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207e8d
    (mov_r64_imm32_effect_step 0x207e86 0x48 0xc0 (by decide) rfl rfl 0xfffffff2)
    (mov_r64_imm32_effect_exact 0x207e86 0x48 0xc0 (by decide) rfl rfl 0xfffffff2)
    h.pc b207e86 rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem op205891 (o : Ordinary r) (h : Reached r k root 0x205891) :
    Changed r k root 0x205894 5 (reg (stage r k) 4) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x205894
    (mov_r64_r64_effect_step 0x205891 0x48 0xe5 (by decide) rfl)
    (mov_r64_r64_effect_exact 0x205891 0x48 0xe5 (by decide) rfl)
    h.pc b205891 rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 5,.rip]; simp; exact ne) rfl

theorem op205894 (o : Ordinary r) (h : Reached r k root 0x205894) :
    Retained r k root 0x205897 ∧
    cc (stage r (k+1)) 4 = decide (reg (stage r k) 2 &&& reg (stage r k) 2 = 0) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x205897
    (test_r64_r64_effect_step 0x205894 0x48 0xd2 (by decide) rfl)
    (test_r64_r64_effect_exact 0x205894 0x48 0xd2 (by decide) rfl)
    h.pc b205894 rfl rfl
  have zero : (flags t).ZF = ((reg (stage r k) 2 &&& reg (stage r k) 2) == 0) := e.flags.2.2.2.1
  refine ⟨Fetched.keep step o (fun j => e.agrees.agree (.reg j) (by simp) rfl),?_⟩
  rw [(Fetched.result step o).next o]
  change cc t 4 = decide (reg (stage r k) 2 &&& reg (stage r k) 2 = 0)
  rw [cc,condHolds_4,zero,Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_eq]

theorem op205899 (o : Ordinary r) (h : Reached r k root 0x205899) :
    Changed r k root 0x2058a0 0 (0xfffffffffffffff2) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2058a0
    (mov_r64_imm32_effect_step 0x205899 0x48 0xc0 (by decide) rfl rfl 0xfffffff2)
    (mov_r64_imm32_effect_exact 0x205899 0x48 0xc0 (by decide) rfl rfl 0xfffffff2)
    h.pc b205899 rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem op2058a0 (o : Ordinary r) (h : Reached r k root 0x2058a0) :
    Changed r k root 0x2058a3 2 (reg (stage r k) 2 + reg (stage r k) 6) ∧
    cc (stage r (k+1)) 2 = decide ((reg (stage r k) 2 + reg (stage r k) 6).toNat ≠ (reg (stage r k) 2).toNat + (reg (stage r k) 6).toNat) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2058a3
    (add_r64_r64_effect_step 0x2058a0 0x48 0xf2 (by decide) rfl)
    (add_r64_r64_effect_exact 0x2058a0 0x48 0xf2 (by decide) rfl)
    h.pc b2058a0 rfl rfl
  refine ⟨Fetched.change step o e.writes ?_,?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.flags,.rip]; simp; exact ne) rfl
  rw [(Fetched.result step o).next o]
  change cc t 2 = decide ((reg (stage r k) 2 + reg (stage r k) 6).toNat ≠ (reg (stage r k) 2).toNat + (reg (stage r k) 6).toNat)
  exact e.flags.1

theorem op2058a7 (o : Ordinary r) (h : Reached r k root 0x2058a7) :
    Changed r k root 0x2058a9 0 (0) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2058a9
    (xor_r32_r32_effect_step 0x2058a7 0xc0 rfl)
    (xor_r32_r32_effect_exact 0x2058a7 0xc0 rfl)
    h.pc b2058a7 rfl rfl
  have val : reg t 0 = (lo (stage r k) 0 ^^^ lo (stage r k) 0).setWidth 64 := e.writes
  rw [BitVec.xor_self] at val
  refine Fetched.change step o val ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem op2058ab (o : Ordinary r) (h : Reached r k root 0x2058ab) :
    Changed r k root 0x2058b0 0 (0x20d210) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2058b0
    (mov_r32_imm32_effect_step 0x2058ab 0xb8 (by unfold MovImmOpcode; decide) 0x20d210)
    (mov_r32_imm32_effect_exact 0x2058ab 0xb8 (by unfold MovImmOpcode; decide) 0x20d210)
    h.pc b2058ab rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem op2058b0 (o : Ordinary r) (h : Reached r k root 0x2058b0) :
    Changed r k root 0x2058b3 7 (reg (stage r k) 7 - reg (stage r k) 0) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2058b3
    (sub_r64_r64_effect_step 0x2058b0 0x48 0xc7 (by decide) rfl)
    (sub_r64_r64_effect_exact 0x2058b0 0x48 0xc7 (by decide) rfl)
    h.pc b2058b0 rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.flags,.rip]; simp; exact ne) rfl

theorem op2058b3 (o : Ordinary r) (h : Reached r k root 0x2058b3) :
    Changed r k root 0x2058b7 7 (reg (stage r k) 7 >>> 4) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2058b7
    (shr_r64_imm8_effect_step 0x2058b3 0x48 0xef 0x4 (by decide) rfl rfl)
    (shr_r64_imm8_effect_exact 0x2058b3 0x48 0xef 0x4 (by decide) rfl rfl)
    h.pc b2058b3 rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.flags,.rip]; simp; exact ne) rfl

theorem op2058b7 (o : Ordinary r) (h : Reached r k root 0x2058b7) :
    Changed r k root 0x2058bd 7 ((BitVec.ofInt 32 ((lo (stage r k) 7).toInt * (0xb823ee09#32).toInt)).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2058bd
    (imul_r32_r32_imm32_effect_step 0x2058b7 0xff rfl 0xb823ee09)
    (imul_r32_r32_imm32_effect_exact 0x2058b7 0xff rfl 0xb823ee09)
    h.pc b2058b7 rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.flags,.rip]; simp; exact ne) rfl

end Transfer
end JobChannel.HTTPS.Agent.Low
