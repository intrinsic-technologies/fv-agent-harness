import Harness.Proofs.Broker.InitCode
import X86Proofs.Instructions.Branch.Triple
import X86Proofs.Instructions.Cmp.Generated.Imm8.Triple
import X86Proofs.Instructions.Inc.Generated.R.Triple
import X86Proofs.Instructions.Mov.Triple
import X86Proofs.Instructions.Movzx.Generated.RM8.Triple
import X86Proofs.Instructions.NopMem.Triple

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
namespace JobChannel.Broker.Linked
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u : X86.State σ}
namespace Binary

variable {origin : X86.State σ}

theorem atea1 (h : Cursor initCode origin s 0xea1) :
    ∃ t, Cursor initCode origin t 0xea4 ∧
      gpr t = setReg (gpr s) 5 (gpr s 4) := by
  obtain ⟨t,go,e⟩ := exec h 0xea4
    (mov_r64_r64_effect_step 0x100000ea1 0x48 0xe5 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100000ea1 0x48 0xe5 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 5) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 5,.rip]; simp; exact ne) rfl

theorem atea4 (h : Cursor initCode origin s 0xea4) :
    ∃ t, Cursor initCode origin t 0xea9 ∧
      gpr t = setReg (gpr s) 0 0x8 := by
  obtain ⟨t,go,e⟩ := exec h 0xea9
    (mov_r32_imm32_effect_step 0x100000ea4 0xb8 (by decide) 0x8)
    (mov_r32_imm32_effect_exact 0x100000ea4 0xb8 (by decide) 0x8)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem atea9 (h : Cursor initCode origin s 0xea9) :
    ∃ t, Cursor initCode origin t 0xeb0 ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := exec h 0xeb0
    (nop_m_effect_step 0x100000ea9 [] (by decide) (by decide) (.base 0 (.d32 0x0)) (by decide) (by decide) (by decide))
    (nop_m_effect_exact 0x100000ea9 [] (by decide) (by decide) (.base 0 (.d32 0x0)) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem ateb0 [DataModel σ] (h : Cursor initCode origin s 0xeb0)
    (read : DataReadable s (gpr s 6 + (gpr s 0 <<< 0) + -8#64) 1) :
    ∃ t, Cursor initCode origin t 0xeb5 ∧
      gpr t = setReg (gpr s) 1 ((memLoad s.external (gpr s 6 + (gpr s 0 <<< 0) + -8#64) 8).setWidth 64) := by
  obtain ⟨t,go,e⟩ := exec h 0xeb5
    (movzx_r32_m8_effect_step_data 0x100000eb0 1 (.sib 6 (some 0) 0 (.d8 0xf8)) (by decide) (by decide) (by decide))
    (movzx_r32_m8_effect_exact_data 0x100000eb0 1 (.sib 6 (some 0) 0 (.d8 0xf8)) (by decide) (by decide) (by decide))
    ⟨h.rip,read⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem ateb8 (h : Cursor initCode origin s 0xeb8) :
    ∃ t, Cursor initCode origin t 0xebb ∧
      gpr t = setReg (gpr s) 0 (gpr s 0 + 1) := by
  obtain ⟨t,go,e⟩ := exec h 0xebb
    (inc_r64_effect_step 0x100000eb8 0x48 0xc0 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x100000eb8 0x48 0xc0 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem atebb (h : Cursor initCode origin s 0xebb) :
    ∃ t, Cursor initCode origin t 0xebf ∧
      gpr t = gpr s ∧
      cond t 5 = !((gpr s 0) == 0x28) := by
  obtain ⟨t,go,e⟩ := exec h 0xebf
    (cmp_r64_imm8_effect_step 0x100000ebb 0x48 0xf8 0x28 (by decide) (by decide) (by decide))
    (cmp_r64_imm8_effect_exact 0x100000ebb 0x48 0xf8 0x28 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (gpr s 0) 0x28 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

theorem atebf [DataModel σ] (h : Cursor initCode origin s 0xebf) :
    ∃ t, Cursor initCode origin t (if cond s 5 then 0xeb0 else 0xec1) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := exec h (if cond s 5 then 0xeb0 else 0xec1)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000ebf) (jcc_rel8_effect_step 0x100000ebf 5 0xef) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000ebf) (jcc_rel8_effect_exact 0x100000ebf 5 0xef) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl
    (by change (if cond s 5 then pcAt 0xeb0 else pcAt 0xec1) = _
        cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

end Binary

end JobChannel.Broker.Linked
