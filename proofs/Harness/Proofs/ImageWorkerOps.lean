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
import Harness.Proofs.ImageLoop
import X86Proofs.Instructions.Sar.Generated.R.Triple
import X86Proofs.Instructions.Imul.Generated.RR.Triple

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.Low
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax
open X86.Machine.Bindings.PhysicalAccess
open Harness.Spec.Runtime Kernel.Spec.PinnedKernel Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
open Device X86Proofs.VM Loop
namespace Channel
open _root_.JobChannel.HTTPS.Agent.Low.Direct (Flow StackPart Protected)
open _root_.JobChannel.HTTPS.Agent.Low.Dispatch (procAddr_val)
open _root_.JobChannel.HTTPS.Agent.Pipes (small_add Stationary)
variable {root ret sp : Word} {r : KernelRun} {k l : Nat} {P : Word → Prop}
variable {m m' : Ram} {slot : Fin 16}
open ForkBytes Dispatch
open Sched (M R)
variable {a b p q x y : Word} {i j n u : Nat} {src dst : Fin 16}

theorem op20bb40 (o : Ordinary r) (h : Reached r k root 0x20bb40) :
    Changed r k root 0x20bb42 0 ((lo (stage r k) 7).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x20bb42
    (mov_r32_r32_effect_step 0x20bb40 0xf8 rfl)
    (mov_r32_r32_effect_exact 0x20bb40 0xf8 rfl)
    h.pc b20bb40 rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem op20bb42 (o : Ordinary r) (h : Reached r k root 0x20bb42)
    (rd : Backed (r.state k).cpu.external ((reg (stage r k) 0 <<< 3) + 0x20d0a0) 8) :
    Changed r k root 0x20bb4a 2 (memLoad (r.state k).cpu.external ((reg (stage r k) 0 <<< 3) + 0x20d0a0) 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have rd := rd.busData
  obtain ⟨t,step,e⟩ := plain h 0x20bb4a
    (mov_r64_m64_effect_step_data 0x20bb42 0x48 (by decide) 2 (.abs (some 0) 3 0x20d0a0) (by decide) rfl rfl)
    (mov_r64_m64_effect_exact_data 0x20bb42 0x48 (by decide) 2 (.abs (some 0) 3 0x20d0a0) (by decide) rfl rfl)
    ⟨h.pc,rd.limit,rd⟩ b20bb42 rfl rfl
  have val : reg t 2 = memLoad (stage r k).external ((reg (stage r k) 0 <<< 3) + 0x20d0a0) 64 := e.writes
  rw [Backed.load (n := 64) rd,stage_ram] at val
  refine Fetched.change step o val ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem op20bb4a (o : Ordinary r) (h : Reached r k root 0x20bb4a) :
    Retained r k root 0x20bb51 ∧
    flags (stage r (k+1)) = cmpSpec (reg (stage r k) 2) 0x4000001 := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x20bb51
    (cmp_r64_imm32_effect_step 0x20bb4a 0x48 0xfa 0x4000001 (by decide) rfl rfl)
    (cmp_r64_imm32_effect_exact 0x20bb4a 0x48 0xfa 0x4000001 (by decide) rfl rfl)
    h.pc b20bb4a rfl rfl
  refine ⟨Fetched.keep step o (fun j => e.agrees.agree (.reg j) (by simp) rfl),?_⟩
  rw [(Fetched.result step o).next o]
  change flags t = cmpSpec (reg (stage r k) 2) 0x4000001
  exact exactFlags e.flags

theorem op20bb57 (o : Ordinary r) (h : Reached r k root 0x20bb57) :
    Changed r k root 0x20bb5e 2 (reg (stage r k) 2 + 0xfffffffffc000000) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x20bb5e
    (add_r64_imm32_effect_step 0x20bb57 0x48 0xc2 0xfc000000 (by decide) rfl rfl)
    (add_r64_imm32_effect_exact 0x20bb57 0x48 0xc2 0xfc000000 (by decide) rfl rfl)
    h.pc b20bb57 rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.flags,.rip]; simp; exact ne) rfl

theorem op20bb5e (o : Ordinary r) (h : Reached r k root 0x20bb5e) :
    Changed r k root 0x20bb62 2 (reg (stage r k) 2 >>> 21) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x20bb62
    (shr_r64_imm8_effect_step 0x20bb5e 0x48 0xea 0x15 (by decide) rfl rfl)
    (shr_r64_imm8_effect_exact 0x20bb5e 0x48 0xea 0x15 (by decide) rfl rfl)
    h.pc b20bb5e rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.flags,.rip]; simp; exact ne) rfl

theorem op20bb62 (o : Ordinary r) (h : Reached r k root 0x20bb62) :
    Retained r k root 0x20bb69 ∧
    flags (stage r (k+1)) = cmpSpec (reg (stage r k) 2) 0x4000 := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x20bb69
    (cmp_r64_imm32_effect_step 0x20bb62 0x48 0xfa 0x4000 (by decide) rfl rfl)
    (cmp_r64_imm32_effect_exact 0x20bb62 0x48 0xfa 0x4000 (by decide) rfl rfl)
    h.pc b20bb62 rfl rfl
  refine ⟨Fetched.keep step o (fun j => e.agrees.agree (.reg j) (by simp) rfl),?_⟩
  rw [(Fetched.result step o).next o]
  change flags t = cmpSpec (reg (stage r k) 2) 0x4000
  exact exactFlags e.flags

theorem op20bb69 (o : Ordinary r) (h : Reached r k root 0x20bb69) :
    Changed r k root 0x20bb6e 1 (0x4000) ∧
    flags (stage r (k+1)) = flags (stage r k) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x20bb6e
    (mov_r32_imm32_effect_step 0x20bb69 0xb9 (by unfold MovImmOpcode; decide) 0x4000)
    (mov_r32_imm32_effect_exact 0x20bb69 0xb9 (by unfold MovImmOpcode; decide) 0x4000)
    h.pc b20bb69 rfl rfl
  refine ⟨Fetched.change step o e.writes ?_,?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl
  rw [(Fetched.result step o).next o]
  exact e.agrees.agree .flags (by change _ ∉ [Component.reg 1,.rip]; decide) rfl

theorem op20bb6e (o : Ordinary r) (h : Reached r k root 0x20bb6e) :
    Changed r k root 0x20bb72 1 (if cc (stage r k) 2 then reg (stage r k) 2 else reg (stage r k) 1) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x20bb72
    (cmov_r64_r64_effect_step 0x20bb6e 2 0x48 (by decide) 0xca rfl (cc (stage r k) 2))
    (cmov_r64_r64_effect_exact 0x20bb6e 2 0x48 (by decide) 0xca rfl (cc (stage r k) 2))
    ⟨h.pc,rfl⟩ b20bb6e rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem op20bb83 (o : Ordinary r) (h : Reached r k root 0x20bb83) :
    Changed r k root 0x20bb85 2 ((lo (stage r k) 6).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x20bb85
    (mov_r32_r32_effect_step 0x20bb83 0xf2 rfl)
    (mov_r32_r32_effect_exact 0x20bb83 0xf2 rfl)
    h.pc b20bb83 rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem op20bb85 (o : Ordinary r) (h : Reached r k root 0x20bb85)
    (rd : Backed (r.state k).cpu.external ((reg (stage r k) 2 <<< 3) + 0x20d0a0) 8) :
    Changed r k root 0x20bb8d 6 (memLoad (r.state k).cpu.external ((reg (stage r k) 2 <<< 3) + 0x20d0a0) 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have rd := rd.busData
  obtain ⟨t,step,e⟩ := plain h 0x20bb8d
    (mov_r64_m64_effect_step_data 0x20bb85 0x48 (by decide) 6 (.abs (some 2) 3 0x20d0a0) (by decide) rfl rfl)
    (mov_r64_m64_effect_exact_data 0x20bb85 0x48 (by decide) 6 (.abs (some 2) 3 0x20d0a0) (by decide) rfl rfl)
    ⟨h.pc,rd.limit,rd⟩ b20bb85 rfl rfl
  have val : reg t 6 = memLoad (stage r k).external ((reg (stage r k) 2 <<< 3) + 0x20d0a0) 64 := e.writes
  rw [Backed.load (n := 64) rd,stage_ram] at val
  refine Fetched.change step o val ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem op20bb8d (o : Ordinary r) (h : Reached r k root 0x20bb8d) :
    Retained r k root 0x20bb94 ∧
    flags (stage r (k+1)) = cmpSpec (reg (stage r k) 6) 0x4000001 := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x20bb94
    (cmp_r64_imm32_effect_step 0x20bb8d 0x48 0xfe 0x4000001 (by decide) rfl rfl)
    (cmp_r64_imm32_effect_exact 0x20bb8d 0x48 0xfe 0x4000001 (by decide) rfl rfl)
    h.pc b20bb8d rfl rfl
  refine ⟨Fetched.keep step o (fun j => e.agrees.agree (.reg j) (by simp) rfl),?_⟩
  rw [(Fetched.result step o).next o]
  change flags t = cmpSpec (reg (stage r k) 6) 0x4000001
  exact exactFlags e.flags

theorem op20bb9b (o : Ordinary r) (h : Reached r k root 0x20bb9b) :
    Changed r k root 0x20bba2 6 (reg (stage r k) 6 + 0xfffffffffc000000) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x20bba2
    (add_r64_imm32_effect_step 0x20bb9b 0x48 0xc6 0xfc000000 (by decide) rfl rfl)
    (add_r64_imm32_effect_exact 0x20bb9b 0x48 0xc6 0xfc000000 (by decide) rfl rfl)
    h.pc b20bb9b rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.flags,.rip]; simp; exact ne) rfl

theorem op20bba2 (o : Ordinary r) (h : Reached r k root 0x20bba2) :
    Changed r k root 0x20bba6 6 (reg (stage r k) 6 >>> 21) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x20bba6
    (shr_r64_imm8_effect_step 0x20bba2 0x48 0xee 0x15 (by decide) rfl rfl)
    (shr_r64_imm8_effect_exact 0x20bba2 0x48 0xee 0x15 (by decide) rfl rfl)
    h.pc b20bba2 rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.flags,.rip]; simp; exact ne) rfl

theorem op20bba6 (o : Ordinary r) (h : Reached r k root 0x20bba6) :
    Retained r k root 0x20bbad ∧
    flags (stage r (k+1)) = cmpSpec (reg (stage r k) 6) 0x4000 := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x20bbad
    (cmp_r64_imm32_effect_step 0x20bba6 0x48 0xfe 0x4000 (by decide) rfl rfl)
    (cmp_r64_imm32_effect_exact 0x20bba6 0x48 0xfe 0x4000 (by decide) rfl rfl)
    h.pc b20bba6 rfl rfl
  refine ⟨Fetched.keep step o (fun j => e.agrees.agree (.reg j) (by simp) rfl),?_⟩
  rw [(Fetched.result step o).next o]
  change flags t = cmpSpec (reg (stage r k) 6) 0x4000
  exact exactFlags e.flags

theorem op20bbad (o : Ordinary r) (h : Reached r k root 0x20bbad) :
    Changed r k root 0x20bbb3 14 (0x4000) ∧
    flags (stage r (k+1)) = flags (stage r k) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x20bbb3
    (mov_r32_imm32_rex_effect_step 0x20bbad 0x41 0xbe (by decide) (by unfold MovImmOpcode; decide) 0x4000)
    (mov_r32_imm32_rex_effect_exact 0x20bbad 0x41 0xbe (by decide) (by unfold MovImmOpcode; decide) 0x4000)
    h.pc b20bbad rfl rfl
  refine ⟨Fetched.change step o e.writes ?_,?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 14,.rip]; simp; exact ne) rfl
  rw [(Fetched.result step o).next o]
  exact e.agrees.agree .flags (by change _ ∉ [Component.reg 14,.rip]; decide) rfl

theorem op20bbb3 (o : Ordinary r) (h : Reached r k root 0x20bbb3) :
    Changed r k root 0x20bbb7 14 (if cc (stage r k) 2 then reg (stage r k) 6 else reg (stage r k) 14) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x20bbb7
    (cmov_r64_r64_effect_step 0x20bbb3 2 0x4c (by decide) 0xf6 rfl (cc (stage r k) 2))
    (cmov_r64_r64_effect_exact 0x20bbb3 2 0x4c (by decide) 0xf6 rfl (cc (stage r k) 2))
    ⟨h.pc,rfl⟩ b20bbb3 rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 14,.rip]; simp; exact ne) rfl

theorem op20bbc1 (o : Ordinary r) (h : Reached r k root 0x20bbc1)
    (rd : Backed (r.state k).cpu.external ((reg (stage r k) 2 <<< 3) + 0x20d120) 8) :
    Changed r k root 0x20bbc9 12 (memLoad (r.state k).cpu.external ((reg (stage r k) 2 <<< 3) + 0x20d120) 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have rd := rd.busData
  obtain ⟨t,step,e⟩ := plain h 0x20bbc9
    (mov_r64_m64_effect_step_data 0x20bbc1 0x4c (by decide) 4 (.abs (some 2) 3 0x20d120) (by decide) rfl rfl)
    (mov_r64_m64_effect_exact_data 0x20bbc1 0x4c (by decide) 4 (.abs (some 2) 3 0x20d120) (by decide) rfl rfl)
    ⟨h.pc,rd.limit,rd⟩ b20bbc1 rfl rfl
  have val : reg t 12 = memLoad (stage r k).external ((reg (stage r k) 2 <<< 3) + 0x20d120) 64 := e.writes
  rw [Backed.load (n := 64) rd,stage_ram] at val
  refine Fetched.change step o val ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 12,.rip]; simp; exact ne) rfl

theorem op20bbc9 (o : Ordinary r) (h : Reached r k root 0x20bbc9) :
    Changed r k root 0x20bbd1 2 (reg (stage r k) 12 + 0x23000) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x20bbd1
    (lea_r64_effect_step 0x20bbc9 0x49 (by decide) 2 (.sib 12 none 0 (.d32 0x23000)) (by decide) rfl rfl)
    (lea_r64_effect_exact 0x20bbc9 0x49 (by decide) 2 (.sib 12 none 0 (.d32 0x23000)) (by decide) rfl rfl)
    h.pc b20bbc9 rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem op20bbd1 (o : Ordinary r) (h : Reached r k root 0x20bbd1) :
    Changed r k root 0x20bbd4 6 (reg (stage r k) 2) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x20bbd4
    (mov_r64_r64_effect_step 0x20bbd1 0x48 0xd6 (by decide) rfl)
    (mov_r64_r64_effect_exact 0x20bbd1 0x48 0xd6 (by decide) rfl)
    h.pc b20bbd1 rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem op20bbd4 (o : Ordinary r) (h : Reached r k root 0x20bbd4) :
    Changed r k root 0x20bbd8 6 (reg (stage r k) 6 >>> 32) ∧
    cc (stage r (k+1)) 4 = decide (reg (stage r k) 6 >>> 32 = 0) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x20bbd8
    (shr_r64_imm8_effect_step 0x20bbd4 0x48 0xee 0x20 (by decide) rfl rfl)
    (shr_r64_imm8_effect_exact 0x20bbd4 0x48 0xee 0x20 (by decide) rfl rfl)
    h.pc b20bbd4 rfl rfl
  have zero : (flags t).ZF = ((reg (stage r k) 6 >>> 32) == 0) := e.flags.2.2.2.1
  refine ⟨Fetched.change step o e.writes ?_,?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.flags,.rip]; simp; exact ne) rfl
  rw [(Fetched.result step o).next o]
  change cc t 4 = decide (reg (stage r k) 6 >>> 32 = 0)
  rw [cc,condHolds_4,zero,Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_eq]

theorem op20bbd8 (o : Ordinary r) (h : Reached r k root 0x20bbd8) :
    Changed r k root 0x20bbe0 6 (reg (stage r k) 12 + (reg (stage r k) 7 <<< 0) + 0x20000) ∧
    flags (stage r (k+1)) = flags (stage r k) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x20bbe0
    (lea_r64_effect_step 0x20bbd8 0x49 (by decide) 6 (.sib 12 (some 7) 0 (.d32 0x20000)) (by decide) rfl rfl)
    (lea_r64_effect_exact 0x20bbd8 0x49 (by decide) 6 (.sib 12 (some 7) 0 (.d32 0x20000)) (by decide) rfl rfl)
    h.pc b20bbd8 rfl rfl
  refine ⟨Fetched.change step o e.writes ?_,?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl
  rw [(Fetched.result step o).next o]
  exact e.agrees.agree .flags (by change _ ∉ [Component.reg 6,.rip]; decide) rfl

theorem op20bbe0 (o : Ordinary r) (h : Reached r k root 0x20bbe0) :
    Changed r k root 0x20bbe4 6 (if cc (stage r k) 4 then reg (stage r k) 2 else reg (stage r k) 6) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x20bbe4
    (cmov_r64_r64_effect_step 0x20bbe0 4 0x48 (by decide) 0xf2 rfl (cc (stage r k) 4))
    (cmov_r64_r64_effect_exact 0x20bbe0 4 0x48 (by decide) 0xf2 rfl (cc (stage r k) 4))
    ⟨h.pc,rfl⟩ b20bbe0 rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem op20bbe4 (o : Ordinary r) (h : Reached r k root 0x20bbe4) :
    Retained r k root 0x20bbe7 ∧
    flags (stage r (k+1)) = cmpSpec (reg (stage r k) 1) (reg (stage r k) 14) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x20bbe7
    (cmp_r64_r64_effect_step 0x20bbe4 0x4c 0xf1 (by decide) rfl)
    (cmp_r64_r64_effect_exact 0x20bbe4 0x4c 0xf1 (by decide) rfl)
    h.pc b20bbe4 rfl rfl
  refine ⟨Fetched.keep step o (fun j => e.agrees.agree (.reg j) (by simp) rfl),?_⟩
  rw [(Fetched.result step o).next o]
  change flags t = cmpSpec (reg (stage r k) 1) (reg (stage r k) 14)
  exact exactFlags e.flags

theorem op20bbe9 (o : Ordinary r) (h : Reached r k root 0x20bbe9) :
    Retained r k root 0x20bbf0 := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x20bbf0
    (nop_m_effect_step 0x20bbe9 [] (by decide) (by decide) (.base 0 (.d32 0)) (by decide) rfl rfl)
    (nop_m_effect_exact 0x20bbe9 [] (by decide) (by decide) (.base 0 (.d32 0)) (by decide) rfl rfl)
    h.pc b20bbe9 rfl rfl
  exact Fetched.keep step o (fun j => e.agrees.agree (.reg j) (by simp) rfl)

theorem op20bbfd (o : Ordinary r) (h : Reached r k root 0x20bbfd) :
    Retained r k root 0x20bc00 ∧
    flags (stage r (k+1)) = cmpSpec (reg (stage r k) 14) (reg (stage r k) 1) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x20bc00
    (cmp_r64_r64_effect_step 0x20bbfd 0x49 0xce (by decide) rfl)
    (cmp_r64_r64_effect_exact 0x20bbfd 0x49 0xce (by decide) rfl)
    h.pc b20bbfd rfl rfl
  refine ⟨Fetched.keep step o (fun j => e.agrees.agree (.reg j) (by simp) rfl),?_⟩
  rw [(Fetched.result step o).next o]
  change flags t = cmpSpec (reg (stage r k) 14) (reg (stage r k) 1)
  exact exactFlags e.flags

theorem op20bc06 (o : Ordinary r) (h : Reached r k root 0x20bc06) :
    Changed r k root 0x20bc0e 1 (reg (stage r k) 12 + 0x3000) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x20bc0e
    (lea_r64_effect_step 0x20bc06 0x49 (by decide) 1 (.sib 12 none 0 (.d32 0x3000)) (by decide) rfl rfl)
    (lea_r64_effect_exact 0x20bc06 0x49 (by decide) 1 (.sib 12 none 0 (.d32 0x3000)) (by decide) rfl rfl)
    h.pc b20bc06 rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem op20bc0e (o : Ordinary r) (h : Reached r k root 0x20bc0e) :
    Changed r k root 0x20bc11 2 (reg (stage r k) 1) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x20bc11
    (mov_r64_r64_effect_step 0x20bc0e 0x48 0xca (by decide) rfl)
    (mov_r64_r64_effect_exact 0x20bc0e 0x48 0xca (by decide) rfl)
    h.pc b20bc0e rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem op20bc11 (o : Ordinary r) (h : Reached r k root 0x20bc11) :
    Changed r k root 0x20bc15 2 (reg (stage r k) 2 >>> 32) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x20bc15
    (shr_r64_imm8_effect_step 0x20bc11 0x48 0xea 0x20 (by decide) rfl rfl)
    (shr_r64_imm8_effect_exact 0x20bc11 0x48 0xea 0x20 (by decide) rfl rfl)
    h.pc b20bc11 rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.flags,.rip]; simp; exact ne) rfl

theorem op20bc18 (o : Ordinary r) (h : Reached r k root 0x20bc18) :
    Retained r k root 0x20bc1b ∧
    cc (stage r (k+1)) 4 = decide (reg (stage r k) 2 &&& reg (stage r k) 2 = 0) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x20bc1b
    (test_r64_r64_effect_step 0x20bc18 0x48 0xd2 (by decide) rfl)
    (test_r64_r64_effect_exact 0x20bc18 0x48 0xd2 (by decide) rfl)
    h.pc b20bc18 rfl rfl
  have zero : (flags t).ZF = ((reg (stage r k) 2 &&& reg (stage r k) 2) == 0) := e.flags.2.2.2.1
  refine ⟨Fetched.keep step o (fun j => e.agrees.agree (.reg j) (by simp) rfl),?_⟩
  rw [(Fetched.result step o).next o]
  change cc t 4 = decide (reg (stage r k) 2 &&& reg (stage r k) 2 = 0)
  rw [cc,condHolds_4,zero,Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_eq]

theorem op20bc1f (o : Ordinary r) (h : Reached r k root 0x20bc1f)
    (rd : Backed (r.state k).cpu.external ((reg (stage r k) 0 <<< 3) + 0x20d120) 8) :
    Changed r k root 0x20bc27 6 (memLoad (r.state k).cpu.external ((reg (stage r k) 0 <<< 3) + 0x20d120) 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have rd := rd.busData
  obtain ⟨t,step,e⟩ := plain h 0x20bc27
    (mov_r64_m64_effect_step_data 0x20bc1f 0x48 (by decide) 6 (.abs (some 0) 3 0x20d120) (by decide) rfl rfl)
    (mov_r64_m64_effect_exact_data 0x20bc1f 0x48 (by decide) 6 (.abs (some 0) 3 0x20d120) (by decide) rfl rfl)
    ⟨h.pc,rd.limit,rd⟩ b20bc1f rfl rfl
  have val : reg t 6 = memLoad (stage r k).external ((reg (stage r k) 0 <<< 3) + 0x20d120) 64 := e.writes
  rw [Backed.load (n := 64) rd,stage_ram] at val
  refine Fetched.change step o val ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem op20bc27 (o : Ordinary r) (h : Reached r k root 0x20bc27) :
    Changed r k root 0x20bc2e 1 (reg (stage r k) 6 + 0x3000) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x20bc2e
    (lea_r64_effect_step 0x20bc27 0x48 (by decide) 1 (.base 6 (.d32 0x3000)) (by decide) rfl rfl)
    (lea_r64_effect_exact 0x20bc27 0x48 (by decide) 1 (.base 6 (.d32 0x3000)) (by decide) rfl rfl)
    h.pc b20bc27 rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem op20bc2e (o : Ordinary r) (h : Reached r k root 0x20bc2e) :
    Changed r k root 0x20bc31 2 (reg (stage r k) 1) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x20bc31
    (mov_r64_r64_effect_step 0x20bc2e 0x48 0xca (by decide) rfl)
    (mov_r64_r64_effect_exact 0x20bc2e 0x48 0xca (by decide) rfl)
    h.pc b20bc2e rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem op20bc31 (o : Ordinary r) (h : Reached r k root 0x20bc31) :
    Changed r k root 0x20bc35 2 (reg (stage r k) 2 >>> 32) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x20bc35
    (shr_r64_imm8_effect_step 0x20bc31 0x48 0xea 0x20 (by decide) rfl rfl)
    (shr_r64_imm8_effect_exact 0x20bc31 0x48 0xea 0x20 (by decide) rfl rfl)
    h.pc b20bc31 rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.flags,.rip]; simp; exact ne) rfl

theorem op20bc39 (o : Ordinary r) (h : Reached r k root 0x20bc39) :
    Changed r k root 0x20bc3d 13 (reg (stage r k) 6 + (reg (stage r k) 7 <<< 0) + 0x0) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x20bc3d
    (lea_r64_effect_step 0x20bc39 0x4c (by decide) 5 (.sib 6 (some 7) 0 .none) (by decide) rfl rfl)
    (lea_r64_effect_exact 0x20bc39 0x4c (by decide) 5 (.sib 6 (some 7) 0 .none) (by decide) rfl rfl)
    h.pc b20bc39 rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 13,.rip]; simp; exact ne) rfl

theorem op20bc3d (o : Ordinary r) (h : Reached r k root 0x20bc3d) :
    Retained r k root 0x20bc40 ∧
    cc (stage r (k+1)) 4 = decide (reg (stage r k) 2 &&& reg (stage r k) 2 = 0) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x20bc40
    (test_r64_r64_effect_step 0x20bc3d 0x48 0xd2 (by decide) rfl)
    (test_r64_r64_effect_exact 0x20bc3d 0x48 0xd2 (by decide) rfl)
    h.pc b20bc3d rfl rfl
  have zero : (flags t).ZF = ((reg (stage r k) 2 &&& reg (stage r k) 2) == 0) := e.flags.2.2.2.1
  refine ⟨Fetched.keep step o (fun j => e.agrees.agree (.reg j) (by simp) rfl),?_⟩
  rw [(Fetched.result step o).next o]
  change cc t 4 = decide (reg (stage r k) 2 &&& reg (stage r k) 2 = 0)
  rw [cc,condHolds_4,zero,Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_eq]

theorem op20bc44 (o : Ordinary r) (h : Reached r k root 0x20bc44)
    (rd : Backed (r.state k).cpu.external ((reg (stage r k) 0 <<< 3) + 0x20d020) 8) :
    Changed r k root 0x20bc4c 3 (memLoad (r.state k).cpu.external ((reg (stage r k) 0 <<< 3) + 0x20d020) 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have rd := rd.busData
  obtain ⟨t,step,e⟩ := plain h 0x20bc4c
    (mov_r64_m64_effect_step_data 0x20bc44 0x48 (by decide) 3 (.abs (some 0) 3 0x20d020) (by decide) rfl rfl)
    (mov_r64_m64_effect_exact_data 0x20bc44 0x48 (by decide) 3 (.abs (some 0) 3 0x20d020) (by decide) rfl rfl)
    ⟨h.pc,rd.limit,rd⟩ b20bc44 rfl rfl
  have val : reg t 3 = memLoad (stage r k).external ((reg (stage r k) 0 <<< 3) + 0x20d020) 64 := e.writes
  rw [Backed.load (n := 64) rd,stage_ram] at val
  refine Fetched.change step o val ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 3,.rip]; simp; exact ne) rfl

theorem op20bc4c (o : Ordinary r) (h : Reached r k root 0x20bc4c) :
    Changed r k root 0x20bc4f 15 (0) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x20bc4f
    (xor_r32_r32_rex_effect_step 0x20bc4c 0x45 0xff (by decide) rfl)
    (xor_r32_r32_rex_effect_exact 0x20bc4c 0x45 0xff (by decide) rfl)
    h.pc b20bc4c rfl rfl
  have val : reg t 15 = (lo (stage r k) 15 ^^^ lo (stage r k) 15).setWidth 64 := e.writes
  rw [BitVec.xor_self] at val
  refine Fetched.change step o val ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 15,.flags,.rip]; simp; exact ne) rfl

theorem op20bd7d (o : Ordinary r) (h : Reached r k root 0x20bd7d) :
    Changed r k root 0x20bd7f 0 (0) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x20bd7f
    (xor_r32_r32_effect_step 0x20bd7d 0xc0 rfl)
    (xor_r32_r32_effect_exact 0x20bd7d 0xc0 rfl)
    h.pc b20bd7d rfl rfl
  have val : reg t 0 = (lo (stage r k) 0 ^^^ lo (stage r k) 0).setWidth 64 := e.writes
  rw [BitVec.xor_self] at val
  refine Fetched.change step o val ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem op20bd81 (o : Ordinary r) (h : Reached r k root 0x20bd81) :
    Changed r k root 0x20bd88 0 (0xfffffffffffffff4) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x20bd88
    (mov_r64_imm32_effect_step 0x20bd81 0x48 0xc0 (by decide) rfl rfl 0xfffffff4)
    (mov_r64_imm32_effect_exact 0x20bd81 0x48 0xc0 (by decide) rfl rfl 0xfffffff4)
    h.pc b20bd81 rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

end Channel
end JobChannel.HTTPS.Agent.Low
