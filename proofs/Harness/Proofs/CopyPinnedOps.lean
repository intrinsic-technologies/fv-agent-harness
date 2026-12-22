import Harness.Proofs.CopySave
import Harness.Proofs.TransferCopyOps
import Harness.Proofs.TransferAdvanceOps
import Harness.Proofs.TransferTranslateOps
import Harness.Proofs.TransferAddressOps
import X86Proofs.Instructions.Mov.Generated.RM.Triple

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

open X86Proofs.VM Loop
namespace Transfer
variable {u l j pos : Nat} {mem mem' : Ram} {buf : Word}
variable {who : Fin 16}
open _root_.JobChannel.Harness (chunkMax)
open Pipes (Over Static Above)
open JobChannel.HTTPS.Agent.Low.Direct (atOffset)
variable {d : Bool} {sp ret hub : Word}

theorem saveCount (o : Ordinary r) (h : Reached r k root p) (part : Slice p [0x48,0x89,0xcb]) :
    Changed r k root (p+3) 3 (reg (stage r k) 1) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h (p+3)
    (mov_r64_r64_effect_step p 0x48 0xcb (by decide) rfl)
    (mov_r64_r64_effect_exact p 0x48 0xcb (by decide) rfl)
    h.pc part rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 3,.rip]; simp; exact ne) rfl

theorem saveDx (o : Ordinary r) (h : Reached r k root p) (part : Slice p [0x49,0x89,0xd6]) :
    Changed r k root (p+3) 14 (reg (stage r k) 2) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h (p+3)
    (mov_r64_r64_effect_step p 0x49 0xd6 (by decide) rfl)
    (mov_r64_r64_effect_exact p 0x49 0xd6 (by decide) rfl)
    h.pc part rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 14,.rip]; simp; exact ne) rfl

theorem saveSi (o : Ordinary r) (h : Reached r k root p) (part : Slice p [0x49,0x89,0xf7]) :
    Changed r k root (p+3) 15 (reg (stage r k) 6) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h (p+3)
    (mov_r64_r64_effect_step p 0x49 0xf7 (by decide) rfl)
    (mov_r64_r64_effect_exact p 0x49 0xf7 (by decide) rfl)
    h.pc part rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 15,.rip]; simp; exact ne) rfl

theorem fromRange (o : Ordinary r) (h : Reached r k root p) (part : Slice p [0x4c,0x89,0xf2]) :
    Changed r k root (p+3) 2 (reg (stage r k) 14) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h (p+3)
    (mov_r64_r64_effect_step p 0x4c 0xf2 (by decide) rfl)
    (mov_r64_r64_effect_exact p 0x4c 0xf2 (by decide) rfl)
    h.pc part rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem toRange (o : Ordinary r) (h : Reached r k root p) (part : Slice p [0x4c,0x89,0xfa]) :
    Changed r k root (p+3) 2 (reg (stage r k) 15) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h (p+3)
    (mov_r64_r64_effect_step p 0x4c 0xfa (by decide) rfl)
    (mov_r64_r64_effect_exact p 0x4c 0xfa (by decide) rfl)
    h.pc part rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem indexDi (o : Ordinary r) (h : Reached r k root p) (part : Slice p [0x48,0x89,0xf9]) :
    Changed r k root (p+3) 1 (reg (stage r k) 7) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h (p+3)
    (mov_r64_r64_effect_step p 0x48 0xf9 (by decide) rfl)
    (mov_r64_r64_effect_exact p 0x48 0xf9 (by decide) rfl)
    h.pc part rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem keepDi (o : Ordinary r) (h : Reached r k root p) (part : Slice p [0x49,0x89,0xfc]) :
    Changed r k root (p+3) 12 (reg (stage r k) 7) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h (p+3)
    (mov_r64_r64_effect_step p 0x49 0xfc (by decide) rfl)
    (mov_r64_r64_effect_exact p 0x49 0xfc (by decide) rfl)
    h.pc part rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 12,.rip]; simp; exact ne) rfl

theorem fromAddress (o : Ordinary r) (h : Reached r k root p) (part : Slice p [0x4c,0x89,0xf6]) :
    Changed r k root (p+3) 6 (reg (stage r k) 14) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h (p+3)
    (mov_r64_r64_effect_step p 0x4c 0xf6 (by decide) rfl)
    (mov_r64_r64_effect_exact p 0x4c 0xf6 (by decide) rfl)
    h.pc part rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem toAddress (o : Ordinary r) (h : Reached r k root p) (part : Slice p [0x4c,0x89,0xfe]) :
    Changed r k root (p+3) 6 (reg (stage r k) 15) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h (p+3)
    (mov_r64_r64_effect_step p 0x4c 0xfe (by decide) rfl)
    (mov_r64_r64_effect_exact p 0x4c 0xfe (by decide) rfl)
    h.pc part rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem restoreDi (o : Ordinary r) (h : Reached r k root p) (part : Slice p [0x4c,0x89,0xe7]) :
    Changed r k root (p+3) 7 (reg (stage r k) 12) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h (p+3)
    (mov_r64_r64_effect_step p 0x4c 0xe7 (by decide) rfl)
    (mov_r64_r64_effect_exact p 0x4c 0xe7 (by decide) rfl)
    h.pc part rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem keepPhysical (o : Ordinary r) (h : Reached r k root p) (part : Slice p [0x49,0x89,0xc4]) :
    Changed r k root (p+3) 12 (reg (stage r k) 0) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h (p+3)
    (mov_r64_r64_effect_step p 0x49 0xc4 (by decide) rfl)
    (mov_r64_r64_effect_exact p 0x49 0xc4 (by decide) rfl)
    h.pc part rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 12,.rip]; simp; exact ne) rfl

theorem fromHub (o : Ordinary r) (h : Reached r k root p) (part : Slice p [0x4c,0x89,0xff]) :
    Changed r k root (p+3) 7 (reg (stage r k) 15) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h (p+3)
    (mov_r64_r64_effect_step p 0x4c 0xff (by decide) rfl)
    (mov_r64_r64_effect_exact p 0x4c 0xff (by decide) rfl)
    h.pc part rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem addCount (o : Ordinary r) (h : Reached r k root p) (part : Slice p [0x48,0x01,0xda]) :
    Changed r k root (p+3) 2 (reg (stage r k) 2 + reg (stage r k) 3) ∧
      cc (stage r (k+1)) 2 = decide ((reg (stage r k) 2 + reg (stage r k) 3).toNat ≠ (reg (stage r k) 2).toNat + (reg (stage r k) 3).toNat) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h (p+3)
    (add_r64_r64_effect_step p 0x48 0xda (by decide) rfl)
    (add_r64_r64_effect_exact p 0x48 0xda (by decide) rfl)
    h.pc part rfl rfl
  refine ⟨Fetched.change step o e.writes ?_,?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.flags,.rip]; simp; exact ne) rfl
  rw [(Fetched.result step o).next o]
  change cc t 2 = decide ((reg (stage r k) 2 + reg (stage r k) 3).toNat ≠ (reg (stage r k) 2).toNat + (reg (stage r k) 3).toNat)
  exact e.flags.1

theorem subBase (o : Ordinary r) (h : Reached r k root p) (part : Slice p [0x48,0x29,0xc1]) :
    Changed r k root (p+3) 1 (reg (stage r k) 1 - reg (stage r k) 0) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h (p+3)
    (sub_r64_r64_effect_step p 0x48 0xc1 (by decide) rfl)
    (sub_r64_r64_effect_exact p 0x48 0xc1 (by decide) rfl)
    h.pc part rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl

theorem shiftBase (o : Ordinary r) (h : Reached r k root p) (part : Slice p [0x48,0xc1,0xe9,0x04]) :
    Changed r k root (p+4) 1 (reg (stage r k) 1 >>> 4) ∧
      cc (stage r (k+1)) 4 = decide (reg (stage r k) 1 >>> 4 = 0) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h (p+4)
    (shr_r64_imm8_effect_step p 0x48 0xe9 4 (by decide) rfl rfl)
    (shr_r64_imm8_effect_exact p 0x48 0xe9 4 (by decide) rfl rfl)
    h.pc part rfl rfl
  have zero : (flags t).ZF = ((reg (stage r k) 1 >>> 4) == 0) := e.flags.2.2.2.1
  refine ⟨Fetched.change step o e.writes ?_,?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl
  rw [(Fetched.result step o).next o]
  change cc t 4 = decide (reg (stage r k) 1 >>> 4 = 0)
  rw [cc,condHolds_4,zero,Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_eq]

theorem checkIndex (o : Ordinary r) (h : Reached r k root p) (part : Slice p [0x69,0xc1,0x09,0xee,0x23,0xb8]) :
    Changed r k root (p+6) 0 ((BitVec.ofInt 32 ((lo (stage r k) 1).toInt * (0xb823ee09#32).toInt)).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h (p+6)
    (imul_r32_r32_imm32_effect_step p 0xc1 rfl 0xb823ee09)
    (imul_r32_r32_imm32_effect_exact p 0xc1 rfl 0xb823ee09)
    h.pc part rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem spillIndex (o : Ordinary r) (h : Reached r k root p) (part : Slice p [0x69,0xc7,0x09,0xee,0x23,0xb8]) :
    Changed r k root (p+6) 0 ((BitVec.ofInt 32 ((lo (stage r k) 7).toInt * (0xb823ee09#32).toInt)).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h (p+6)
    (imul_r32_r32_imm32_effect_step p 0xc7 rfl 0xb823ee09)
    (imul_r32_r32_imm32_effect_exact p 0xc7 rfl 0xb823ee09)
    h.pc part rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem argIndex (o : Ordinary r) (h : Reached r k root p) (part : Slice p [0x89,0xc7]) :
    Changed r k root (p+2) 7 ((lo (stage r k) 0).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h (p+2)
    (mov_r32_r32_effect_step p 0xc7 rfl)
    (mov_r32_r32_effect_exact p 0xc7 rfl)
    h.pc part rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem requireWrite (o : Ordinary r) (h : Reached r k root p) (part : Slice p [0xb9,0x01,0x00,0x00,0x00]) :
    Changed r k root (p+5) 1 (0x00000001) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h (p+5)
    (mov_r32_imm32_effect_step p 0xb9 (by unfold MovImmOpcode; decide) 0x00000001)
    (mov_r32_imm32_effect_exact p 0xb9 (by unfold MovImmOpcode; decide) 0x00000001)
    h.pc part rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem clearAnswer (o : Ordinary r) (h : Reached r k root p) (part : Slice p [0x31,0xc0]) :
    Changed r k root (p+2) 0 (0) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h (p+2)
    (xor_r32_r32_effect_step p 0xc0 rfl)
    (xor_r32_r32_effect_exact p 0xc0 rfl)
    h.pc part rfl rfl
  have val : reg t 0 = (lo (stage r k) 0 ^^^ lo (stage r k) 0).setWidth 64 := e.writes
  rw [BitVec.xor_self] at val
  refine Fetched.change step o val ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem testAnswer (o : Ordinary r) (h : Reached r k root p) (part : Slice p [0x48,0x85,0xc0]) :
    Retained r k root (p+3) ∧
      cc (stage r (k+1)) 4 = decide (reg (stage r k) 0 = 0) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h (p+3)
    (test_r64_r64_effect_step p 0x48 0xc0 (by decide) rfl)
    (test_r64_r64_effect_exact p 0x48 0xc0 (by decide) rfl)
    h.pc part rfl rfl
  have zero : (flags t).ZF = ((reg (stage r k) 0 &&& reg (stage r k) 0) == 0) := e.flags.2.2.2.1
  refine ⟨Fetched.keep step o (fun j => e.agrees.agree (.reg j) (by simp) rfl),?_⟩
  rw [(Fetched.result step o).next o]
  change cc t 4 = decide (reg (stage r k) 0 = 0)
  rw [cc,condHolds_4,zero,BitVec.and_self,Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_eq]

theorem testCount (o : Ordinary r) (h : Reached r k root p) (part : Slice p [0x48,0x85,0xdb]) :
    Retained r k root (p+3) ∧
      cc (stage r (k+1)) 4 = decide (reg (stage r k) 3 = 0) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h (p+3)
    (test_r64_r64_effect_step p 0x48 0xdb (by decide) rfl)
    (test_r64_r64_effect_exact p 0x48 0xdb (by decide) rfl)
    h.pc part rfl rfl
  have zero : (flags t).ZF = ((reg (stage r k) 3 &&& reg (stage r k) 3) == 0) := e.flags.2.2.2.1
  refine ⟨Fetched.keep step o (fun j => e.agrees.agree (.reg j) (by simp) rfl),?_⟩
  rw [(Fetched.result step o).next o]
  change cc t 4 = decide (reg (stage r k) 3 = 0)
  rw [cc,condHolds_4,zero,BitVec.and_self,Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_eq]

theorem offsetFrom (o : Ordinary r) (h : Reached r k root p) (part : Slice p [0x44,0x89,0xf0]) :
    Changed r k root (p+3) 0 ((lo (stage r k) 14).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h (p+3)
    (mov_r32_r32_rex_effect_step p 0x44 0xf0 (by decide) rfl)
    (mov_r32_r32_rex_effect_exact p 0x44 0xf0 (by decide) rfl)
    h.pc part rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem offsetTo (o : Ordinary r) (h : Reached r k root p) (part : Slice p [0x44,0x89,0xf8]) :
    Changed r k root (p+3) 0 ((lo (stage r k) 15).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h (p+3)
    (mov_r32_r32_rex_effect_step p 0x44 0xf8 (by decide) rfl)
    (mov_r32_r32_rex_effect_exact p 0x44 0xf8 (by decide) rfl)
    h.pc part rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem compareCount (o : Ordinary r) (h : Reached r k root p) (part : Slice p [0x49,0x39,0xdd]) :
    Retained r k root (p+3) ∧
      flags (stage r (k+1)) = cmpSpec (reg (stage r k) 13) (reg (stage r k) 3) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h (p+3)
    (cmp_r64_r64_effect_step p 0x49 0xdd (by decide) rfl)
    (cmp_r64_r64_effect_exact p 0x49 0xdd (by decide) rfl)
    h.pc part rfl rfl
  refine ⟨Fetched.keep step o (fun j => e.agrees.agree (.reg j) (by simp) rfl),?_⟩
  rw [(Fetched.result step o).next o]
  change flags t = cmpSpec (reg (stage r k) 13) (reg (stage r k) 3)
  exact exactFlags e.flags

theorem chooseCount (o : Ordinary r) (h : Reached r k root p) (part : Slice p [0x4c,0x0f,0x43,0xeb]) :
    Changed r k root (p+4) 13 (if cc (stage r k) 3 then reg (stage r k) 3 else reg (stage r k) 13) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h (p+4)
    (cmov_r64_r64_effect_step p 3 0x4c (by decide) 0xeb rfl (cc (stage r k) 3))
    (cmov_r64_r64_effect_exact p 3 0x4c (by decide) 0xeb rfl (cc (stage r k) 3))
    ⟨h.pc,rfl⟩ part rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 13,.rip]; simp; exact ne) rfl

theorem directBase (o : Ordinary r) (h : Reached r k root p) (part : Slice p [0x48,0xb9,0x00,0x00,0x00,0x00,0x00,0x80,0xff,0xff]) :
    Changed r k root (p+10) 1 (0xffff800000000000) ∧
      cc (stage r (k+1)) 4 = cc (stage r k) 4 := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h (p+10)
    (mov_r64_imm64_effect_step p 0x48 0xb9 (by decide) (by unfold MovImmOpcode; decide) 0xffff800000000000)
    (mov_r64_imm64_effect_exact p 0x48 0xb9 (by decide) (by unfold MovImmOpcode; decide) 0xffff800000000000)
    h.pc part rfl rfl
  refine ⟨Fetched.change step o e.writes ?_,?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl
  rw [(Fetched.result step o).next o]
  change cc t 4 = cc (stage r k) 4
  rw [cc,cc,show flags t = flags (stage r k) from e.agrees.agree .flags (by simp) rfl]

theorem fromAlias (o : Ordinary r) (h : Reached r k root p) (part : Slice p [0x49,0x8d,0x34,0x0c]) :
    Changed r k root (p+4) 6 (reg (stage r k) 12 + (reg (stage r k) 1 <<< 0) + 0) ∧
      cc (stage r (k+1)) 4 = cc (stage r k) 4 := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h (p+4)
    (lea_r64_effect_step p 0x49 (by decide) 6 (.sib 12 (some 1) 0 .none) (by decide) rfl rfl)
    (lea_r64_effect_exact p 0x49 (by decide) 6 (.sib 12 (some 1) 0 .none) (by decide) rfl rfl)
    h.pc part rfl rfl
  refine ⟨Fetched.change step o e.writes ?_,?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl
  rw [(Fetched.result step o).next o]
  change cc t 4 = cc (stage r k) 4
  rw [cc,cc,show flags t = flags (stage r k) from e.agrees.agree .flags (by simp) rfl]

theorem toAlias (o : Ordinary r) (h : Reached r k root p) (part : Slice p [0x49,0x8d,0x3c,0x0c]) :
    Changed r k root (p+4) 7 (reg (stage r k) 12 + (reg (stage r k) 1 <<< 0) + 0) ∧
      cc (stage r (k+1)) 4 = cc (stage r k) 4 := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h (p+4)
    (lea_r64_effect_step p 0x49 (by decide) 7 (.sib 12 (some 1) 0 .none) (by decide) rfl rfl)
    (lea_r64_effect_exact p 0x49 (by decide) 7 (.sib 12 (some 1) 0 .none) (by decide) rfl rfl)
    h.pc part rfl rfl
  refine ⟨Fetched.change step o e.writes ?_,?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl
  rw [(Fetched.result step o).next o]
  change cc t 4 = cc (stage r k) 4
  rw [cc,cc,show flags t = flags (stage r k) from e.agrees.agree .flags (by simp) rfl]

theorem decreaseCount (o : Ordinary r) (h : Reached r k root p) (part : Slice p [0x4c,0x29,0xeb]) :
    Changed r k root (p+3) 3 (reg (stage r k) 3 - reg (stage r k) 13) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h (p+3)
    (sub_r64_r64_effect_step p 0x4c 0xeb (by decide) rfl)
    (sub_r64_r64_effect_exact p 0x4c 0xeb (by decide) rfl)
    h.pc part rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 3,.flags,.rip]; simp; exact ne) rfl

theorem loadAnswer (o : Ordinary r) (h : Reached r k root p) (part : Slice p [0x48,0x8b,0x45,0xd0])
    (rd : Backed (r.state k).cpu.external (reg (stage r k) 5 + 0xffffffffffffffd0) 8) :
    Changed r k root (p+4) 0 (memLoad (r.state k).cpu.external (reg (stage r k) 5 + 0xffffffffffffffd0) 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have rd := rd.busData
  obtain ⟨t,step,e⟩ := plain h (p+4)
    (mov_r64_m64_effect_step_data p 0x48 (by decide) 0 (.base 5 (.d8 0xd0)) (by decide) rfl rfl)
    (mov_r64_m64_effect_exact_data p 0x48 (by decide) 0 (.base 5 (.d8 0xd0)) (by decide) rfl rfl)
    ⟨h.pc,rd.limit,rd⟩ part rfl rfl
  have val : reg t 0 = (memLoad (stage r k).external (reg (stage r k) 5 + 0xffffffffffffffd0) 64) := e.writes
  rw [Backed.load (n := 64) rd,stage_ram] at val
  refine Fetched.change step o val ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem loadIndex (o : Ordinary r) (h : Reached r k root p) (part : Slice p [0x8b,0x7d,0xcc])
    (rd : Backed (r.state k).cpu.external (reg (stage r k) 5 + 0xffffffffffffffcc) 4) :
    Changed r k root (p+3) 7 ((memLoad (r.state k).cpu.external (reg (stage r k) 5 + 0xffffffffffffffcc) 32).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have rd := rd.busData
  obtain ⟨t,step,e⟩ := plain h (p+3)
    (mov_r32_m32_low_effect_step_data p 7 (.base 5 (.d8 0xcc)) (by decide) rfl rfl)
    (mov_r32_m32_low_effect_exact_data p 7 (.base 5 (.d8 0xcc)) (by decide) rfl rfl)
    ⟨h.pc,rd.limit,rd⟩ part rfl rfl
  have val : reg t 7 = (memLoad (stage r k).external (reg (stage r k) 5 + 0xffffffffffffffcc) 32).setWidth 64 := e.writes
  rw [Backed.load (n := 32) rd,stage_ram] at val
  refine Fetched.change step o val ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

end Transfer
end JobChannel.HTTPS.Agent.Low
