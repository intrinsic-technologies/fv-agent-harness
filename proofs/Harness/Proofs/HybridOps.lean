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

theorem op207b91 (o : Ordinary r) (h : Reached r k root 0x207b91) :
    Changed r k root 0x207b94 5 (reg (stage r k) 4) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207b94
    (mov_r64_r64_effect_step 0x207b91 0x48 0xe5 (by decide) rfl)
    (mov_r64_r64_effect_exact 0x207b91 0x48 0xe5 (by decide) rfl)
    h.pc b207b91 rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 5,.rip]; simp; exact ne) rfl

theorem op207b94 (o : Ordinary r) (h : Reached r k root 0x207b94) :
    Changed r k root 0x207b96 0 ((lo (stage r k) 7).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207b96
    (mov_r32_r32_effect_step 0x207b94 0xf8 rfl)
    (mov_r32_r32_effect_exact 0x207b94 0xf8 rfl)
    h.pc b207b94 rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem op207b96 (o : Ordinary r) (h : Reached r k root 0x207b96)
    (rd : Backed (r.state k).cpu.external ((reg (stage r k) 0 <<< 3) + 0x20d020) 8) :
    Changed r k root 0x207b9e 1 (memLoad (r.state k).cpu.external ((reg (stage r k) 0 <<< 3) + 0x20d020) 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have rd := rd.busData
  obtain ⟨t,step,e⟩ := plain h 0x207b9e
    (mov_r64_m64_effect_step_data 0x207b96 0x48 (by decide) 1 (.abs (some 0) 3 0x20d020) (by decide) rfl rfl)
    (mov_r64_m64_effect_exact_data 0x207b96 0x48 (by decide) 1 (.abs (some 0) 3 0x20d020) (by decide) rfl rfl)
    ⟨h.pc,rd.limit,rd⟩ b207b96 rfl rfl
  have val : reg t 1 = memLoad (stage r k).external ((reg (stage r k) 0 <<< 3) + 0x20d020) 64 := e.writes
  rw [Backed.load (n := 64) rd,stage_ram] at val
  refine Fetched.change step o val ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem op207b9e (o : Ordinary r) (h : Reached r k root 0x207b9e)
    (rd : Backed (r.state k).cpu.external ((reg (stage r k) 0 <<< 3) + 0x20d0a0) 8) :
    Changed r k root 0x207ba6 2 (memLoad (r.state k).cpu.external ((reg (stage r k) 0 <<< 3) + 0x20d0a0) 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have rd := rd.busData
  obtain ⟨t,step,e⟩ := plain h 0x207ba6
    (mov_r64_m64_effect_step_data 0x207b9e 0x48 (by decide) 2 (.abs (some 0) 3 0x20d0a0) (by decide) rfl rfl)
    (mov_r64_m64_effect_exact_data 0x207b9e 0x48 (by decide) 2 (.abs (some 0) 3 0x20d0a0) (by decide) rfl rfl)
    ⟨h.pc,rd.limit,rd⟩ b207b9e rfl rfl
  have val : reg t 2 = memLoad (stage r k).external ((reg (stage r k) 0 <<< 3) + 0x20d0a0) 64 := e.writes
  rw [Backed.load (n := 64) rd,stage_ram] at val
  refine Fetched.change step o val ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem op207ba6 (o : Ordinary r) (h : Reached r k root 0x207ba6) :
    Changed r k root 0x207ba9 7 (reg (stage r k) 6) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207ba9
    (mov_r64_r64_effect_step 0x207ba6 0x48 0xf7 (by decide) rfl)
    (mov_r64_r64_effect_exact 0x207ba6 0x48 0xf7 (by decide) rfl)
    h.pc b207ba6 rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem op207ba9 (o : Ordinary r) (h : Reached r k root 0x207ba9) :
    Changed r k root 0x207bad 7 (reg (stage r k) 7 >>> 26) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207bad
    (shr_r64_imm8_effect_step 0x207ba9 0x48 0xef 0x1a (by decide) rfl rfl)
    (shr_r64_imm8_effect_exact 0x207ba9 0x48 0xef 0x1a (by decide) rfl rfl)
    h.pc b207ba9 rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.flags,.rip]; simp; exact ne) rfl

theorem op207bad (o : Ordinary r) (h : Reached r k root 0x207bad) :
    Retained r k root 0x207bb1 ∧
    flags (stage r (k+1)) = cmpSpec (reg (stage r k) 7) 0x40 := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207bb1
    (cmp_r64_imm8_effect_step 0x207bad 0x48 0xff 0x40 (by decide) rfl rfl)
    (cmp_r64_imm8_effect_exact 0x207bad 0x48 0xff 0x40 (by decide) rfl rfl)
    h.pc b207bad rfl rfl
  refine ⟨Fetched.keep step o (fun j => e.agrees.agree (.reg j) (by simp) rfl),?_⟩
  rw [(Fetched.result step o).next o]
  change flags t = cmpSpec (reg (stage r k) 7) 0x40
  exact exactFlags e.flags

theorem op207bb3 (o : Ordinary r) (h : Reached r k root 0x207bb3)
    (rd : Backed (r.state k).cpu.external ((reg (stage r k) 0 <<< 3) + 0x20d120) 8) :
    Changed r k root 0x207bbb 0 (memLoad (r.state k).cpu.external ((reg (stage r k) 0 <<< 3) + 0x20d120) 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have rd := rd.busData
  obtain ⟨t,step,e⟩ := plain h 0x207bbb
    (mov_r64_m64_effect_step_data 0x207bb3 0x48 (by decide) 0 (.abs (some 0) 3 0x20d120) (by decide) rfl rfl)
    (mov_r64_m64_effect_exact_data 0x207bb3 0x48 (by decide) 0 (.abs (some 0) 3 0x20d120) (by decide) rfl rfl)
    ⟨h.pc,rd.limit,rd⟩ b207bb3 rfl rfl
  have val : reg t 0 = memLoad (stage r k).external ((reg (stage r k) 0 <<< 3) + 0x20d120) 64 := e.writes
  rw [Backed.load (n := 64) rd,stage_ram] at val
  refine Fetched.change step o val ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem op207bbb (o : Ordinary r) (h : Reached r k root 0x207bbb) :
    Changed r k root 0x207bc2 7 (reg (stage r k) 0 + 0x3000) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207bc2
    (lea_r64_effect_step 0x207bbb 0x48 (by decide) 7 (.base 0 (.d32 0x3000)) (by decide) rfl rfl)
    (lea_r64_effect_exact 0x207bbb 0x48 (by decide) 7 (.base 0 (.d32 0x3000)) (by decide) rfl rfl)
    h.pc b207bbb rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem op207bc2 (o : Ordinary r) (h : Reached r k root 0x207bc2) :
    Changed r k root 0x207bc5 8 (reg (stage r k) 7) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207bc5
    (mov_r64_r64_effect_step 0x207bc2 0x49 0xf8 (by decide) rfl)
    (mov_r64_r64_effect_exact 0x207bc2 0x49 0xf8 (by decide) rfl)
    h.pc b207bc2 rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 8,.rip]; simp; exact ne) rfl

theorem op207bc5 (o : Ordinary r) (h : Reached r k root 0x207bc5) :
    Changed r k root 0x207bc9 8 (reg (stage r k) 8 >>> 32) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207bc9
    (shr_r64_imm8_effect_step 0x207bc5 0x49 0xe8 0x20 (by decide) rfl rfl)
    (shr_r64_imm8_effect_exact 0x207bc5 0x49 0xe8 0x20 (by decide) rfl rfl)
    h.pc b207bc5 rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 8,.flags,.rip]; simp; exact ne) rfl

theorem op207bc9 (o : Ordinary r) (h : Reached r k root 0x207bc9) :
    Changed r k root 0x207bd3 9 (0xffff800000003000) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207bd3
    (mov_r64_imm64_effect_step 0x207bc9 0x49 0xb9 (by decide) (by unfold MovImmOpcode; decide) 0xffff800000003000)
    (mov_r64_imm64_effect_exact 0x207bc9 0x49 0xb9 (by decide) (by unfold MovImmOpcode; decide) 0xffff800000003000)
    h.pc b207bc9 rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 9,.rip]; simp; exact ne) rfl

theorem op207bd3 (o : Ordinary r) (h : Reached r k root 0x207bd3) :
    Changed r k root 0x207bd6 9 (reg (stage r k) 9 + reg (stage r k) 0) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207bd6
    (add_r64_r64_effect_step 0x207bd3 0x49 0xc1 (by decide) rfl)
    (add_r64_r64_effect_exact 0x207bd3 0x49 0xc1 (by decide) rfl)
    h.pc b207bd3 rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 9,.flags,.rip]; simp; exact ne) rfl

theorem op207bd6 (o : Ordinary r) (h : Reached r k root 0x207bd6) :
    Retained r k root 0x207bd9 ∧
    cc (stage r (k+1)) 4 = decide (reg (stage r k) 8 &&& reg (stage r k) 8 = 0) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207bd9
    (test_r64_r64_effect_step 0x207bd6 0x4d 0xc0 (by decide) rfl)
    (test_r64_r64_effect_exact 0x207bd6 0x4d 0xc0 (by decide) rfl)
    h.pc b207bd6 rfl rfl
  have zero : (flags t).ZF = ((reg (stage r k) 8 &&& reg (stage r k) 8) == 0) := e.flags.2.2.2.1
  refine ⟨Fetched.keep step o (fun j => e.agrees.agree (.reg j) (by simp) rfl),?_⟩
  rw [(Fetched.result step o).next o]
  change cc t 4 = decide (reg (stage r k) 8 &&& reg (stage r k) 8 = 0)
  rw [cc,condHolds_4,zero,Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_eq]

theorem op207bd9 (o : Ordinary r) (h : Reached r k root 0x207bd9) :
    Changed r k root 0x207bdd 9 (if cc (stage r k) 4 then reg (stage r k) 7 else reg (stage r k) 9) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207bdd
    (cmov_r64_r64_effect_step 0x207bd9 4 0x4c (by decide) 0xcf rfl (cc (stage r k) 4))
    (cmov_r64_r64_effect_exact 0x207bd9 4 0x4c (by decide) 0xcf rfl (cc (stage r k) 4))
    ⟨h.pc,rfl⟩ b207bd9 rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 9,.rip]; simp; exact ne) rfl

theorem op207bdd (o : Ordinary r) (h : Reached r k root 0x207bdd) :
    Changed r k root 0x207be7 0 (0xffffffff00000000) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207be7
    (mov_r64_imm64_effect_step 0x207bdd 0x48 0xb8 (by decide) (by unfold MovImmOpcode; decide) 0xffffffff00000000)
    (mov_r64_imm64_effect_exact 0x207bdd 0x48 0xb8 (by decide) (by unfold MovImmOpcode; decide) 0xffffffff00000000)
    h.pc b207bdd rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem op207be7 (o : Ordinary r) (h : Reached r k root 0x207be7) :
    Changed r k root 0x207bea 0 (reg (stage r k) 0 + reg (stage r k) 6) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207bea
    (add_r64_r64_effect_step 0x207be7 0x48 0xf0 (by decide) rfl)
    (add_r64_r64_effect_exact 0x207be7 0x48 0xf0 (by decide) rfl)
    h.pc b207be7 rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem op207bea (o : Ordinary r) (h : Reached r k root 0x207bea) :
    Changed r k root 0x207bee 0 (reg (stage r k) 0 >>> 12) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207bee
    (shr_r64_imm8_effect_step 0x207bea 0x48 0xe8 0xc (by decide) rfl rfl)
    (shr_r64_imm8_effect_exact 0x207bea 0x48 0xe8 0xc (by decide) rfl rfl)
    h.pc b207bea rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem op207bee (o : Ordinary r) (h : Reached r k root 0x207bee)
    (rd : Backed (r.state k).cpu.external (reg (stage r k) 9 + (reg (stage r k) 0 <<< 3) + 0x0) 8) :
    Changed r k root 0x207bf2 0 (memLoad (r.state k).cpu.external (reg (stage r k) 9 + (reg (stage r k) 0 <<< 3) + 0x0) 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have rd := rd.busData
  obtain ⟨t,step,e⟩ := plain h 0x207bf2
    (mov_r64_m64_effect_step_data 0x207bee 0x49 (by decide) 0 (.sib 9 (some 0) 3 .none) (by decide) rfl rfl)
    (mov_r64_m64_effect_exact_data 0x207bee 0x49 (by decide) 0 (.sib 9 (some 0) 3 .none) (by decide) rfl rfl)
    ⟨h.pc,rd.limit,rd⟩ b207bee rfl rfl
  have val : reg t 0 = memLoad (stage r k).external (reg (stage r k) 9 + (reg (stage r k) 0 <<< 3) + 0x0) 64 := e.writes
  rw [Backed.load (n := 64) rd,stage_ram] at val
  refine Fetched.change step o val ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem op207bf2 (o : Ordinary r) (h : Reached r k root 0x207bf2) :
    Changed r k root 0x207bf4 7 ((lo (stage r k) 0).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207bf4
    (mov_r32_r32_effect_step 0x207bf2 0xc7 rfl)
    (mov_r32_r32_effect_exact 0x207bf2 0xc7 rfl)
    h.pc b207bf2 rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem op207bf4 (o : Ordinary r) (h : Reached r k root 0x207bf4) :
    Changed r k root 0x207bf6 7 ((~~~(lo (stage r k) 7)).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207bf6
    (not_r32_effect_step 0x207bf4 0xd7 rfl rfl)
    (not_r32_effect_exact 0x207bf4 0xd7 rfl rfl)
    h.pc b207bf4 rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem op207bf6 (o : Ordinary r) (h : Reached r k root 0x207bf6) :
    Retained r k root 0x207bfa ∧
    cc (stage r (k+1)) 4 = decide ((reg (stage r k) 7).setWidth 8 &&& 0x5 = 0) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207bfa
    (test_r8_imm8_effect_step 0x207bf6 0x40 0xc7 0x5 (by decide) rfl rfl)
    (test_r8_imm8_effect_exact 0x207bf6 0x40 0xc7 0x5 (by decide) rfl rfl)
    h.pc b207bf6 rfl rfl
  have zero : (flags t).ZF = (((reg (stage r k) 7).setWidth 8 &&& 0x5) == 0) := e.flags.2.2.2.1
  refine ⟨Fetched.keep step o (fun j => e.agrees.agree (.reg j) (by simp) rfl),?_⟩
  rw [(Fetched.result step o).next o]
  change cc t 4 = decide ((reg (stage r k) 7).setWidth 8 &&& 0x5 = 0)
  rw [cc,condHolds_4,zero,Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_eq]

theorem op207c00 (o : Ordinary r) (h : Reached r k root 0x207c00) :
    Changed r k root 0x207c0a 7 (0xffffffffff000) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207c0a
    (mov_r64_imm64_effect_step 0x207c00 0x48 0xbf (by decide) (by unfold MovImmOpcode; decide) 0xffffffffff000)
    (mov_r64_imm64_effect_exact 0x207c00 0x48 0xbf (by decide) (by unfold MovImmOpcode; decide) 0xffffffffff000)
    h.pc b207c00 rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem op207c0a (o : Ordinary r) (h : Reached r k root 0x207c0a) :
    Changed r k root 0x207c0d 0 (reg (stage r k) 0 &&& reg (stage r k) 7) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207c0d
    (and_r64_r64_effect_step 0x207c0a 0x48 0xf8 (by decide) rfl)
    (and_r64_r64_effect_exact 0x207c0a 0x48 0xf8 (by decide) rfl)
    h.pc b207c0a rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem op207c0d (o : Ordinary r) (h : Reached r k root 0x207c0d) :
    Changed r k root 0x207c10 2 (reg (stage r k) 2 + reg (stage r k) 1) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207c10
    (add_r64_r64_effect_step 0x207c0d 0x48 0xca (by decide) rfl)
    (add_r64_r64_effect_exact 0x207c0d 0x48 0xca (by decide) rfl)
    h.pc b207c0d rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.flags,.rip]; simp; exact ne) rfl

theorem op207c10 (o : Ordinary r) (h : Reached r k root 0x207c10) :
    Changed r k root 0x207c16 6 ((lo (stage r k) 6 &&& 0xfff).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207c16
    (and_r32_imm32_effect_step 0x207c10 0xe6 0xfff rfl rfl)
    (and_r32_imm32_effect_exact 0x207c10 0xe6 0xfff rfl rfl)
    h.pc b207c10 rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.flags,.rip]; simp; exact ne) rfl

theorem op207c16 (o : Ordinary r) (h : Reached r k root 0x207c16) :
    Changed r k root 0x207c19 6 (reg (stage r k) 6 ||| reg (stage r k) 0) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207c19
    (or_r64_r64_effect_step 0x207c16 0x48 0xc6 (by decide) rfl)
    (or_r64_r64_effect_exact 0x207c16 0x48 0xc6 (by decide) rfl)
    h.pc b207c16 rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.flags,.rip]; simp; exact ne) rfl

theorem op207c19 (o : Ordinary r) (h : Reached r k root 0x207c19) :
    Changed r k root 0x207c1b 7 (0) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207c1b
    (xor_r32_r32_effect_step 0x207c19 0xff rfl)
    (xor_r32_r32_effect_exact 0x207c19 0xff rfl)
    h.pc b207c19 rfl rfl
  have val : reg t 7 = (lo (stage r k) 7 ^^^ lo (stage r k) 7).setWidth 64 := e.writes
  rw [BitVec.xor_self] at val
  refine Fetched.change step o val ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.flags,.rip]; simp; exact ne) rfl

theorem op207c1b (o : Ordinary r) (h : Reached r k root 0x207c1b) :
    Retained r k root 0x207c1e ∧
    flags (stage r (k+1)) = cmpSpec (reg (stage r k) 0) (reg (stage r k) 2) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207c1e
    (cmp_r64_r64_effect_step 0x207c1b 0x48 0xd0 (by decide) rfl)
    (cmp_r64_r64_effect_exact 0x207c1b 0x48 0xd0 (by decide) rfl)
    h.pc b207c1b rfl rfl
  refine ⟨Fetched.keep step o (fun j => e.agrees.agree (.reg j) (by simp) rfl),?_⟩
  rw [(Fetched.result step o).next o]
  change flags t = cmpSpec (reg (stage r k) 0) (reg (stage r k) 2)
  exact exactFlags e.flags

theorem op207c1e (o : Ordinary r) (h : Reached r k root 0x207c1e) :
    Changed r k root 0x207c22 6 (if cc (stage r k) 3 then reg (stage r k) 7 else reg (stage r k) 6) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207c22
    (cmov_r64_r64_effect_step 0x207c1e 3 0x48 (by decide) 0xf7 rfl (cc (stage r k) 3))
    (cmov_r64_r64_effect_exact 0x207c1e 3 0x48 (by decide) 0xf7 rfl (cc (stage r k) 3))
    ⟨h.pc,rfl⟩ b207c1e rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem op207c22 (o : Ordinary r) (h : Reached r k root 0x207c22) :
    Retained r k root 0x207c25 ∧
    flags (stage r (k+1)) = cmpSpec (reg (stage r k) 0) (reg (stage r k) 1) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207c25
    (cmp_r64_r64_effect_step 0x207c22 0x48 0xc8 (by decide) rfl)
    (cmp_r64_r64_effect_exact 0x207c22 0x48 0xc8 (by decide) rfl)
    h.pc b207c22 rfl rfl
  refine ⟨Fetched.keep step o (fun j => e.agrees.agree (.reg j) (by simp) rfl),?_⟩
  rw [(Fetched.result step o).next o]
  change flags t = cmpSpec (reg (stage r k) 0) (reg (stage r k) 1)
  exact exactFlags e.flags

theorem op207c25 (o : Ordinary r) (h : Reached r k root 0x207c25) :
    Changed r k root 0x207c29 6 (if cc (stage r k) 2 then reg (stage r k) 7 else reg (stage r k) 6) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207c29
    (cmov_r64_r64_effect_step 0x207c25 2 0x48 (by decide) 0xf7 rfl (cc (stage r k) 2))
    (cmov_r64_r64_effect_exact 0x207c25 2 0x48 (by decide) 0xf7 rfl (cc (stage r k) 2))
    ⟨h.pc,rfl⟩ b207c25 rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem op207c29 (o : Ordinary r) (h : Reached r k root 0x207c29) :
    Changed r k root 0x207c2c 0 (reg (stage r k) 6) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207c2c
    (mov_r64_r64_effect_step 0x207c29 0x48 0xf0 (by decide) rfl)
    (mov_r64_r64_effect_exact 0x207c29 0x48 0xf0 (by decide) rfl)
    h.pc b207c29 rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem op207c2e (o : Ordinary r) (h : Reached r k root 0x207c2e) :
    Changed r k root 0x207c31 7 (reg (stage r k) 6) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207c31
    (mov_r64_r64_effect_step 0x207c2e 0x48 0xf7 (by decide) rfl)
    (mov_r64_r64_effect_exact 0x207c2e 0x48 0xf7 (by decide) rfl)
    h.pc b207c2e rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem op207c31 (o : Ordinary r) (h : Reached r k root 0x207c31) :
    Changed r k root 0x207c35 7 (reg (stage r k) 7 >>> 33) ∧
    cc (stage r (k+1)) 4 = decide (reg (stage r k) 7 >>> 33 = 0) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207c35
    (shr_r64_imm8_effect_step 0x207c31 0x48 0xef 0x21 (by decide) rfl rfl)
    (shr_r64_imm8_effect_exact 0x207c31 0x48 0xef 0x21 (by decide) rfl rfl)
    h.pc b207c31 rfl rfl
  have zero : (flags t).ZF = ((reg (stage r k) 7 >>> 33) == 0) := e.flags.2.2.2.1
  refine ⟨Fetched.change step o e.writes ?_,?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.flags,.rip]; simp; exact ne) rfl
  rw [(Fetched.result step o).next o]
  change cc t 4 = decide (reg (stage r k) 7 >>> 33 = 0)
  rw [cc,condHolds_4,zero,Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_eq]

theorem op207c3b (o : Ordinary r) (h : Reached r k root 0x207c3b) :
    Changed r k root 0x207c45 7 (0xfffffffe00000000) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207c45
    (mov_r64_imm64_effect_step 0x207c3b 0x48 0xbf (by decide) (by unfold MovImmOpcode; decide) 0xfffffffe00000000)
    (mov_r64_imm64_effect_exact 0x207c3b 0x48 0xbf (by decide) (by unfold MovImmOpcode; decide) 0xfffffffe00000000)
    h.pc b207c3b rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem op207c45 (o : Ordinary r) (h : Reached r k root 0x207c45) :
    Changed r k root 0x207c48 7 (reg (stage r k) 7 + reg (stage r k) 6) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207c48
    (add_r64_r64_effect_step 0x207c45 0x48 0xf7 (by decide) rfl)
    (add_r64_r64_effect_exact 0x207c45 0x48 0xf7 (by decide) rfl)
    h.pc b207c45 rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.flags,.rip]; simp; exact ne) rfl

theorem op207c48 (o : Ordinary r) (h : Reached r k root 0x207c48) :
    Changed r k root 0x207c4c 7 (reg (stage r k) 7 >>> 21) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207c4c
    (shr_r64_imm8_effect_step 0x207c48 0x48 0xef 0x15 (by decide) rfl rfl)
    (shr_r64_imm8_effect_exact 0x207c48 0x48 0xef 0x15 (by decide) rfl rfl)
    h.pc b207c48 rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.flags,.rip]; simp; exact ne) rfl

theorem op207c4c (o : Ordinary r) (h : Reached r k root 0x207c4c) :
    Retained r k root 0x207c53 ∧
    flags (stage r (k+1)) = cmpSpec (reg (stage r k) 2) 0x4000001 := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207c53
    (cmp_r64_imm32_effect_step 0x207c4c 0x48 0xfa 0x4000001 (by decide) rfl rfl)
    (cmp_r64_imm32_effect_exact 0x207c4c 0x48 0xfa 0x4000001 (by decide) rfl rfl)
    h.pc b207c4c rfl rfl
  refine ⟨Fetched.keep step o (fun j => e.agrees.agree (.reg j) (by simp) rfl),?_⟩
  rw [(Fetched.result step o).next o]
  change flags t = cmpSpec (reg (stage r k) 2) 0x4000001
  exact exactFlags e.flags

theorem op207c55 (o : Ordinary r) (h : Reached r k root 0x207c55) :
    Changed r k root 0x207c58 8 (0) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207c58
    (xor_r32_r32_rex_effect_step 0x207c55 0x45 0xc0 (by decide) rfl)
    (xor_r32_r32_rex_effect_exact 0x207c55 0x45 0xc0 (by decide) rfl)
    h.pc b207c55 rfl rfl
  have val : reg t 8 = (lo (stage r k) 8 ^^^ lo (stage r k) 8).setWidth 64 := e.writes
  rw [BitVec.xor_self] at val
  refine Fetched.change step o val ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 8,.flags,.rip]; simp; exact ne) rfl

theorem op207c58 (o : Ordinary r) (h : Reached r k root 0x207c58) :
    Retained r k root 0x207c5b ∧
    flags (stage r (k+1)) = cmpSpec (reg (stage r k) 7) (reg (stage r k) 8) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207c5b
    (cmp_r64_r64_effect_step 0x207c58 0x4c 0xc7 (by decide) rfl)
    (cmp_r64_r64_effect_exact 0x207c58 0x4c 0xc7 (by decide) rfl)
    h.pc b207c58 rfl rfl
  refine ⟨Fetched.keep step o (fun j => e.agrees.agree (.reg j) (by simp) rfl),?_⟩
  rw [(Fetched.result step o).next o]
  change flags t = cmpSpec (reg (stage r k) 7) (reg (stage r k) 8)
  exact exactFlags e.flags

theorem op207c62 (o : Ordinary r) (h : Reached r k root 0x207c62) :
    Changed r k root 0x207c69 9 (reg (stage r k) 2 + 0xfffffffffc000000) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207c69
    (lea_r64_effect_step 0x207c62 0x4c (by decide) 1 (.base 2 (.d32 0xfc000000)) (by decide) rfl rfl)
    (lea_r64_effect_exact 0x207c62 0x4c (by decide) 1 (.base 2 (.d32 0xfc000000)) (by decide) rfl rfl)
    h.pc b207c62 rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 9,.rip]; simp; exact ne) rfl

theorem op207c69 (o : Ordinary r) (h : Reached r k root 0x207c69) :
    Changed r k root 0x207c6d 9 (reg (stage r k) 9 >>> 21) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207c6d
    (shr_r64_imm8_effect_step 0x207c69 0x49 0xe9 0x15 (by decide) rfl rfl)
    (shr_r64_imm8_effect_exact 0x207c69 0x49 0xe9 0x15 (by decide) rfl rfl)
    h.pc b207c69 rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 9,.flags,.rip]; simp; exact ne) rfl

theorem op207c6d (o : Ordinary r) (h : Reached r k root 0x207c6d) :
    Retained r k root 0x207c74 ∧
    flags (stage r (k+1)) = cmpSpec (reg (stage r k) 9) 0x4000 := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207c74
    (cmp_r64_imm32_effect_step 0x207c6d 0x49 0xf9 0x4000 (by decide) rfl rfl)
    (cmp_r64_imm32_effect_exact 0x207c6d 0x49 0xf9 0x4000 (by decide) rfl rfl)
    h.pc b207c6d rfl rfl
  refine ⟨Fetched.keep step o (fun j => e.agrees.agree (.reg j) (by simp) rfl),?_⟩
  rw [(Fetched.result step o).next o]
  change flags t = cmpSpec (reg (stage r k) 9) 0x4000
  exact exactFlags e.flags

theorem op207c74 (o : Ordinary r) (h : Reached r k root 0x207c74) :
    Changed r k root 0x207c7a 8 (0x4000) ∧
    flags (stage r (k+1)) = flags (stage r k) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207c7a
    (mov_r32_imm32_rex_effect_step 0x207c74 0x41 0xb8 (by decide) (by unfold MovImmOpcode; decide) 0x4000)
    (mov_r32_imm32_rex_effect_exact 0x207c74 0x41 0xb8 (by decide) (by unfold MovImmOpcode; decide) 0x4000)
    h.pc b207c74 rfl rfl
  refine ⟨Fetched.change step o e.writes ?_,?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 8,.rip]; simp; exact ne) rfl
  rw [(Fetched.result step o).next o]
  exact e.agrees.agree .flags (by change _ ∉ [Component.reg 8,.rip]; decide) rfl

theorem op207c7a (o : Ordinary r) (h : Reached r k root 0x207c7a) :
    Changed r k root 0x207c7e 8 (if cc (stage r k) 2 then reg (stage r k) 9 else reg (stage r k) 8) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207c7e
    (cmov_r64_r64_effect_step 0x207c7a 2 0x4d (by decide) 0xc1 rfl (cc (stage r k) 2))
    (cmov_r64_r64_effect_exact 0x207c7a 2 0x4d (by decide) 0xc1 rfl (cc (stage r k) 2))
    ⟨h.pc,rfl⟩ b207c7a rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 8,.rip]; simp; exact ne) rfl

theorem op207c7e (o : Ordinary r) (h : Reached r k root 0x207c7e) :
    Retained r k root 0x207c81 ∧
    flags (stage r (k+1)) = cmpSpec (reg (stage r k) 7) (reg (stage r k) 8) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207c81
    (cmp_r64_r64_effect_step 0x207c7e 0x4c 0xc7 (by decide) rfl)
    (cmp_r64_r64_effect_exact 0x207c7e 0x4c 0xc7 (by decide) rfl)
    h.pc b207c7e rfl rfl
  refine ⟨Fetched.keep step o (fun j => e.agrees.agree (.reg j) (by simp) rfl),?_⟩
  rw [(Fetched.result step o).next o]
  change flags t = cmpSpec (reg (stage r k) 7) (reg (stage r k) 8)
  exact exactFlags e.flags

theorem op207c83 (o : Ordinary r) (h : Reached r k root 0x207c83)
    (rd : Backed (r.state k).cpu.external ((reg (stage r k) 0 <<< 3) + 0x20d120) 8) :
    Changed r k root 0x207c8b 0 (memLoad (r.state k).cpu.external ((reg (stage r k) 0 <<< 3) + 0x20d120) 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have rd := rd.busData
  obtain ⟨t,step,e⟩ := plain h 0x207c8b
    (mov_r64_m64_effect_step_data 0x207c83 0x48 (by decide) 0 (.abs (some 0) 3 0x20d120) (by decide) rfl rfl)
    (mov_r64_m64_effect_exact_data 0x207c83 0x48 (by decide) 0 (.abs (some 0) 3 0x20d120) (by decide) rfl rfl)
    ⟨h.pc,rd.limit,rd⟩ b207c83 rfl rfl
  have val : reg t 0 = memLoad (stage r k).external ((reg (stage r k) 0 <<< 3) + 0x20d120) 64 := e.writes
  rw [Backed.load (n := 64) rd,stage_ram] at val
  refine Fetched.change step o val ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem op207c8b (o : Ordinary r) (h : Reached r k root 0x207c8b) :
    Changed r k root 0x207c92 8 (reg (stage r k) 0 + 0x23000) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207c92
    (lea_r64_effect_step 0x207c8b 0x4c (by decide) 0 (.base 0 (.d32 0x23000)) (by decide) rfl rfl)
    (lea_r64_effect_exact 0x207c8b 0x4c (by decide) 0 (.base 0 (.d32 0x23000)) (by decide) rfl rfl)
    h.pc b207c8b rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 8,.rip]; simp; exact ne) rfl

theorem op207c92 (o : Ordinary r) (h : Reached r k root 0x207c92) :
    Changed r k root 0x207c95 9 (reg (stage r k) 8) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207c95
    (mov_r64_r64_effect_step 0x207c92 0x4d 0xc1 (by decide) rfl)
    (mov_r64_r64_effect_exact 0x207c92 0x4d 0xc1 (by decide) rfl)
    h.pc b207c92 rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 9,.rip]; simp; exact ne) rfl

theorem op207c95 (o : Ordinary r) (h : Reached r k root 0x207c95) :
    Changed r k root 0x207c99 9 (reg (stage r k) 9 >>> 32) ∧
    cc (stage r (k+1)) 4 = decide (reg (stage r k) 9 >>> 32 = 0) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207c99
    (shr_r64_imm8_effect_step 0x207c95 0x49 0xe9 0x20 (by decide) rfl rfl)
    (shr_r64_imm8_effect_exact 0x207c95 0x49 0xe9 0x20 (by decide) rfl rfl)
    h.pc b207c95 rfl rfl
  have zero : (flags t).ZF = ((reg (stage r k) 9 >>> 32) == 0) := e.flags.2.2.2.1
  refine ⟨Fetched.change step o e.writes ?_,?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 9,.flags,.rip]; simp; exact ne) rfl
  rw [(Fetched.result step o).next o]
  change cc t 4 = decide (reg (stage r k) 9 >>> 32 = 0)
  rw [cc,condHolds_4,zero,Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_eq]

theorem op207c99 (o : Ordinary r) (h : Reached r k root 0x207c99) :
    Changed r k root 0x207ca3 9 (0xffff800000003000) ∧
    flags (stage r (k+1)) = flags (stage r k) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207ca3
    (mov_r64_imm64_effect_step 0x207c99 0x49 0xb9 (by decide) (by unfold MovImmOpcode; decide) 0xffff800000003000)
    (mov_r64_imm64_effect_exact 0x207c99 0x49 0xb9 (by decide) (by unfold MovImmOpcode; decide) 0xffff800000003000)
    h.pc b207c99 rfl rfl
  refine ⟨Fetched.change step o e.writes ?_,?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 9,.rip]; simp; exact ne) rfl
  rw [(Fetched.result step o).next o]
  exact e.agrees.agree .flags (by change _ ∉ [Component.reg 9,.rip]; decide) rfl

theorem op207ca3 (o : Ordinary r) (h : Reached r k root 0x207ca3) :
    Changed r k root 0x207cab 0 (reg (stage r k) 0 + (reg (stage r k) 9 <<< 0) + 0x20000) ∧
    flags (stage r (k+1)) = flags (stage r k) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207cab
    (lea_r64_effect_step 0x207ca3 0x4a (by decide) 0 (.sib 0 (some 9) 0 (.d32 0x20000)) (by decide) rfl rfl)
    (lea_r64_effect_exact 0x207ca3 0x4a (by decide) 0 (.sib 0 (some 9) 0 (.d32 0x20000)) (by decide) rfl rfl)
    h.pc b207ca3 rfl rfl
  refine ⟨Fetched.change step o e.writes ?_,?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl
  rw [(Fetched.result step o).next o]
  exact e.agrees.agree .flags (by change _ ∉ [Component.reg 0,.rip]; decide) rfl

theorem op207cab (o : Ordinary r) (h : Reached r k root 0x207cab) :
    Changed r k root 0x207caf 0 (if cc (stage r k) 4 then reg (stage r k) 8 else reg (stage r k) 0) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207caf
    (cmov_r64_r64_effect_step 0x207cab 4 0x49 (by decide) 0xc0 rfl (cc (stage r k) 4))
    (cmov_r64_r64_effect_exact 0x207cab 4 0x49 (by decide) 0xc0 rfl (cc (stage r k) 4))
    ⟨h.pc,rfl⟩ b207cab rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem op207caf (o : Ordinary r) (h : Reached r k root 0x207caf)
    (rd : Backed (r.state k).cpu.external (reg (stage r k) 0 + (reg (stage r k) 7 <<< 3) + 0x0) 8) :
    Changed r k root 0x207cb3 7 (memLoad (r.state k).cpu.external (reg (stage r k) 0 + (reg (stage r k) 7 <<< 3) + 0x0) 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have rd := rd.busData
  obtain ⟨t,step,e⟩ := plain h 0x207cb3
    (mov_r64_m64_effect_step_data 0x207caf 0x48 (by decide) 7 (.sib 0 (some 7) 3 .none) (by decide) rfl rfl)
    (mov_r64_m64_effect_exact_data 0x207caf 0x48 (by decide) 7 (.sib 0 (some 7) 3 .none) (by decide) rfl rfl)
    ⟨h.pc,rd.limit,rd⟩ b207caf rfl rfl
  have val : reg t 7 = memLoad (stage r k).external (reg (stage r k) 0 + (reg (stage r k) 7 <<< 3) + 0x0) 64 := e.writes
  rw [Backed.load (n := 64) rd,stage_ram] at val
  refine Fetched.change step o val ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem op207cb3 (o : Ordinary r) (h : Reached r k root 0x207cb3) :
    Changed r k root 0x207cb5 0 ((lo (stage r k) 7).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207cb5
    (mov_r32_r32_effect_step 0x207cb3 0xf8 rfl)
    (mov_r32_r32_effect_exact 0x207cb3 0xf8 rfl)
    h.pc b207cb3 rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem op207cb5 (o : Ordinary r) (h : Reached r k root 0x207cb5) :
    Changed r k root 0x207cb7 0 ((~~~(lo (stage r k) 0)).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207cb7
    (not_r32_effect_step 0x207cb5 0xd0 rfl rfl)
    (not_r32_effect_exact 0x207cb5 0xd0 rfl rfl)
    h.pc b207cb5 rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem op207cb7 (o : Ordinary r) (h : Reached r k root 0x207cb7) :
    Retained r k root 0x207cb9 ∧
    cc (stage r (k+1)) 4 = decide ((reg (stage r k) 0).setWidth 8 &&& 0x85 = 0) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207cb9
    (test_al_imm8_effect_step 0x207cb7 0x85)
    (test_al_imm8_effect_exact 0x207cb7 0x85)
    h.pc b207cb7 rfl rfl
  have zero : (flags t).ZF = (((reg (stage r k) 0).setWidth 8 &&& 0x85) == 0) := e.flags.2.2.2.1
  refine ⟨Fetched.keep step o (fun j => e.agrees.agree (.reg j) (by simp) rfl),?_⟩
  rw [(Fetched.result step o).next o]
  change cc t 4 = decide ((reg (stage r k) 0).setWidth 8 &&& 0x85 = 0)
  rw [cc,condHolds_4,zero,Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_eq]

theorem op207cbb (o : Ordinary r) (h : Reached r k root 0x207cbb) :
    Changed r k root 0x207cbd 0 (0) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207cbd
    (xor_r32_r32_effect_step 0x207cbb 0xc0 rfl)
    (xor_r32_r32_effect_exact 0x207cbb 0xc0 rfl)
    h.pc b207cbb rfl rfl
  have val : reg t 0 = (lo (stage r k) 0 ^^^ lo (stage r k) 0).setWidth 64 := e.writes
  rw [BitVec.xor_self] at val
  refine Fetched.change step o val ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem op207cbd (o : Ordinary r) (h : Reached r k root 0x207cbd) :
    Retained r k root 0x207cc3 ∧
    cc (stage r (k+1)) 4 = decide (lo (stage r k) 7 &&& 0x1ff000 = 0) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207cc3
    (test_r32_imm32_effect_step 0x207cbd 0xc7 0x1ff000 rfl rfl)
    (test_r32_imm32_effect_exact 0x207cbd 0xc7 0x1ff000 rfl rfl)
    h.pc b207cbd rfl rfl
  have zero : (flags t).ZF = ((lo (stage r k) 7 &&& 0x1ff000) == 0) := e.flags.2.2.2.1
  refine ⟨Fetched.keep step o (fun j => e.agrees.agree (.reg j) (by simp) rfl),?_⟩
  rw [(Fetched.result step o).next o]
  change cc t 4 = decide (lo (stage r k) 7 &&& 0x1ff000 = 0)
  rw [cc,condHolds_4,zero,Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_eq]

theorem op207cc5 (o : Ordinary r) (h : Reached r k root 0x207cc5) :
    Changed r k root 0x207ccf 8 (0xffffffffff000) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207ccf
    (mov_r64_imm64_effect_step 0x207cc5 0x49 0xb8 (by decide) (by unfold MovImmOpcode; decide) 0xffffffffff000)
    (mov_r64_imm64_effect_exact 0x207cc5 0x49 0xb8 (by decide) (by unfold MovImmOpcode; decide) 0xffffffffff000)
    h.pc b207cc5 rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 8,.rip]; simp; exact ne) rfl

theorem op207ccf (o : Ordinary r) (h : Reached r k root 0x207ccf) :
    Changed r k root 0x207cd2 7 (reg (stage r k) 7 &&& reg (stage r k) 8) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207cd2
    (and_r64_r64_effect_step 0x207ccf 0x4c 0xc7 (by decide) rfl)
    (and_r64_r64_effect_exact 0x207ccf 0x4c 0xc7 (by decide) rfl)
    h.pc b207ccf rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.flags,.rip]; simp; exact ne) rfl

theorem op207cd2 (o : Ordinary r) (h : Reached r k root 0x207cd2) :
    Changed r k root 0x207cd9 8 (reg (stage r k) 1 + 0x4000000) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207cd9
    (lea_r64_effect_step 0x207cd2 0x4c (by decide) 0 (.base 1 (.d32 0x4000000)) (by decide) rfl rfl)
    (lea_r64_effect_exact 0x207cd2 0x4c (by decide) 0 (.base 1 (.d32 0x4000000)) (by decide) rfl rfl)
    h.pc b207cd2 rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 8,.rip]; simp; exact ne) rfl

theorem op207cd9 (o : Ordinary r) (h : Reached r k root 0x207cd9) :
    Retained r k root 0x207cdc ∧
    flags (stage r (k+1)) = cmpSpec (reg (stage r k) 7) (reg (stage r k) 8) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207cdc
    (cmp_r64_r64_effect_step 0x207cd9 0x4c 0xc7 (by decide) rfl)
    (cmp_r64_r64_effect_exact 0x207cd9 0x4c 0xc7 (by decide) rfl)
    h.pc b207cd9 rfl rfl
  refine ⟨Fetched.keep step o (fun j => e.agrees.agree (.reg j) (by simp) rfl),?_⟩
  rw [(Fetched.result step o).next o]
  change flags t = cmpSpec (reg (stage r k) 7) (reg (stage r k) 8)
  exact exactFlags e.flags

theorem op207cde (o : Ordinary r) (h : Reached r k root 0x207cde) :
    Changed r k root 0x207ce5 0 (reg (stage r k) 7 + 0x200000) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207ce5
    (lea_r64_effect_step 0x207cde 0x48 (by decide) 0 (.base 7 (.d32 0x200000)) (by decide) rfl rfl)
    (lea_r64_effect_exact 0x207cde 0x48 (by decide) 0 (.base 7 (.d32 0x200000)) (by decide) rfl rfl)
    h.pc b207cde rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem op207ce5 (o : Ordinary r) (h : Reached r k root 0x207ce5) :
    Changed r k root 0x207ce8 2 (reg (stage r k) 2 + reg (stage r k) 1) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207ce8
    (add_r64_r64_effect_step 0x207ce5 0x48 0xca (by decide) rfl)
    (add_r64_r64_effect_exact 0x207ce5 0x48 0xca (by decide) rfl)
    h.pc b207ce5 rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.flags,.rip]; simp; exact ne) rfl

theorem op207ce8 (o : Ordinary r) (h : Reached r k root 0x207ce8) :
    Retained r k root 0x207ceb ∧
    flags (stage r (k+1)) = cmpSpec (reg (stage r k) 0) (reg (stage r k) 2) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207ceb
    (cmp_r64_r64_effect_step 0x207ce8 0x48 0xd0 (by decide) rfl)
    (cmp_r64_r64_effect_exact 0x207ce8 0x48 0xd0 (by decide) rfl)
    h.pc b207ce8 rfl rfl
  refine ⟨Fetched.keep step o (fun j => e.agrees.agree (.reg j) (by simp) rfl),?_⟩
  rw [(Fetched.result step o).next o]
  change flags t = cmpSpec (reg (stage r k) 0) (reg (stage r k) 2)
  exact exactFlags e.flags

theorem op207ced (o : Ordinary r) (h : Reached r k root 0x207ced) :
    Changed r k root 0x207cef 0 (0) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207cef
    (xor_r32_r32_effect_step 0x207ced 0xc0 rfl)
    (xor_r32_r32_effect_exact 0x207ced 0xc0 rfl)
    h.pc b207ced rfl rfl
  have val : reg t 0 = (lo (stage r k) 0 ^^^ lo (stage r k) 0).setWidth 64 := e.writes
  rw [BitVec.xor_self] at val
  refine Fetched.change step o val ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem op207cf1 (o : Ordinary r) (h : Reached r k root 0x207cf1) :
    Changed r k root 0x207cf7 6 ((lo (stage r k) 6 &&& 0x1fffff).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207cf7
    (and_r32_imm32_effect_step 0x207cf1 0xe6 0x1fffff rfl rfl)
    (and_r32_imm32_effect_exact 0x207cf1 0xe6 0x1fffff rfl rfl)
    h.pc b207cf1 rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.flags,.rip]; simp; exact ne) rfl

theorem op207cf7 (o : Ordinary r) (h : Reached r k root 0x207cf7) :
    Changed r k root 0x207cfa 7 (reg (stage r k) 7 ||| reg (stage r k) 6) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207cfa
    (or_r64_r64_effect_step 0x207cf7 0x48 0xf7 (by decide) rfl)
    (or_r64_r64_effect_exact 0x207cf7 0x48 0xf7 (by decide) rfl)
    h.pc b207cf7 rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.flags,.rip]; simp; exact ne) rfl

theorem op207cfa (o : Ordinary r) (h : Reached r k root 0x207cfa) :
    Changed r k root 0x207cfd 0 (reg (stage r k) 7) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207cfd
    (mov_r64_r64_effect_step 0x207cfa 0x48 0xf8 (by decide) rfl)
    (mov_r64_r64_effect_exact 0x207cfa 0x48 0xf8 (by decide) rfl)
    h.pc b207cfa rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem op2056b1 (o : Ordinary r) (h : Reached r k root 0x2056b1) :
    Changed r k root 0x2056b4 5 (reg (stage r k) 4) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2056b4
    (mov_r64_r64_effect_step 0x2056b1 0x48 0xe5 (by decide) rfl)
    (mov_r64_r64_effect_exact 0x2056b1 0x48 0xe5 (by decide) rfl)
    h.pc b2056b1 rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 5,.rip]; simp; exact ne) rfl

theorem op2056b4 (o : Ordinary r) (h : Reached r k root 0x2056b4) :
    Changed r k root 0x2056b9 0 (0x20d210) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2056b9
    (mov_r32_imm32_effect_step 0x2056b4 0xb8 (by unfold MovImmOpcode; decide) 0x20d210)
    (mov_r32_imm32_effect_exact 0x2056b4 0xb8 (by unfold MovImmOpcode; decide) 0x20d210)
    h.pc b2056b4 rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem op2056b9 (o : Ordinary r) (h : Reached r k root 0x2056b9) :
    Changed r k root 0x2056bc 7 (reg (stage r k) 7 - reg (stage r k) 0) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2056bc
    (sub_r64_r64_effect_step 0x2056b9 0x48 0xc7 (by decide) rfl)
    (sub_r64_r64_effect_exact 0x2056b9 0x48 0xc7 (by decide) rfl)
    h.pc b2056b9 rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.flags,.rip]; simp; exact ne) rfl

theorem op2056bc (o : Ordinary r) (h : Reached r k root 0x2056bc) :
    Changed r k root 0x2056c0 7 (reg (stage r k) 7 >>> 4) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2056c0
    (shr_r64_imm8_effect_step 0x2056bc 0x48 0xef 0x4 (by decide) rfl rfl)
    (shr_r64_imm8_effect_exact 0x2056bc 0x48 0xef 0x4 (by decide) rfl rfl)
    h.pc b2056bc rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.flags,.rip]; simp; exact ne) rfl

theorem op2056c0 (o : Ordinary r) (h : Reached r k root 0x2056c0) :
    Changed r k root 0x2056c6 7 ((BitVec.ofInt 32 ((lo (stage r k) 7).toInt * (0xb823ee09#32).toInt)).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2056c6
    (imul_r32_r32_imm32_effect_step 0x2056c0 0xff rfl 0xb823ee09)
    (imul_r32_r32_imm32_effect_exact 0x2056c0 0xff rfl 0xb823ee09)
    h.pc b2056c0 rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.flags,.rip]; simp; exact ne) rfl

end Transfer
end JobChannel.HTTPS.Agent.Low
