import Harness.Proofs.Broker.InitCode
import X86Proofs.Instructions.Branch.Triple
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

theorem atec1 (h : Cursor initCode origin s 0xec1) :
    ∃ t, Cursor initCode origin t 0xec8 ∧
      gpr t = setReg (gpr s) 0 (-8#64) := by
  obtain ⟨t,go,e⟩ := exec h 0xec8
    (mov_r64_imm32_effect_step 0x100000ec1 0x48 0xc0 (by decide) (by decide) (by decide) 0xfffffff8)
    (mov_r64_imm32_effect_exact 0x100000ec1 0x48 0xc0 (by decide) (by decide) (by decide) 0xfffffff8)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem atec8 (h : Cursor initCode origin s 0xec8) :
    ∃ t, Cursor initCode origin t 0xed0 ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := exec h 0xed0
    (nop_m_effect_step 0x100000ec8 [] (by decide) (by decide) (.sib 0 (some 0) 0 (.d32 0x0)) (by decide) (by decide) (by decide))
    (nop_m_effect_exact 0x100000ec8 [] (by decide) (by decide) (.sib 0 (some 0) 0 (.d32 0x0)) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem ated0 [DataModel σ] (h : Cursor initCode origin s 0xed0)
    (read : DataReadable s (gpr s 2 + (gpr s 0 <<< 0) + 12) 1) :
    ∃ t, Cursor initCode origin t 0xed5 ∧
      gpr t = setReg (gpr s) 1 ((memLoad s.external (gpr s 2 + (gpr s 0 <<< 0) + 12) 8).setWidth 64) := by
  obtain ⟨t,go,e⟩ := exec h 0xed5
    (movzx_r32_m8_effect_step_data 0x100000ed0 1 (.sib 2 (some 0) 0 (.d8 0xc)) (by decide) (by decide) (by decide))
    (movzx_r32_m8_effect_exact_data 0x100000ed0 1 (.sib 2 (some 0) 0 (.d8 0xc)) (by decide) (by decide) (by decide))
    ⟨h.rip,read⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem ated9 (h : Cursor initCode origin s 0xed9) :
    ∃ t, Cursor initCode origin t 0xedc ∧
      gpr t = setReg (gpr s) 0 (gpr s 0 + 1) ∧
      cond t 5 = !((gpr s 0 + 1) == 0) := by
  obtain ⟨t,go,e⟩ := exec h 0xedc
    (inc_r64_effect_step 0x100000ed9 0x48 0xc0 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x100000ed9 0x48 0xc0 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · refine written (t := t) (s := s) (d := 0) e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl
  · have f : CoreTransfer.status t = (incSpec (CoreTransfer.status s) (gpr s 0)).2 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f]
    rfl

theorem atedc [DataModel σ] (h : Cursor initCode origin s 0xedc) :
    ∃ t, Cursor initCode origin t (if cond s 5 then 0xed0 else 0xede) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := exec h (if cond s 5 then 0xed0 else 0xede)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000edc) (jcc_rel8_effect_step 0x100000edc 5 0xf2) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000edc) (jcc_rel8_effect_exact 0x100000edc 5 0xf2) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl
    (by change (if cond s 5 then pcAt 0xed0 else pcAt 0xede) = _
        cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

end Binary

end JobChannel.Broker.Linked
