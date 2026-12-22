import Harness.Proofs.Controller.DriveCode
import X86Proofs.Instructions.Add.Generated.Imm8.Triple
import X86Proofs.Instructions.Branch.Triple
import X86Proofs.Instructions.Mov.Generated.R8Imm8.Triple
import X86Proofs.Instructions.Mov.Triple

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
namespace JobChannel.Controller
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u : X86.State σ}

variable {origin : X86.State σ}

theorem at438 (h : Compiled.Cursor dispatchCode origin s 0x438) :
    ∃ t, Compiled.Cursor dispatchCode origin t 0x43b ∧
      gpr t = setReg (gpr s) 13 ((dword s 2).setWidth 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x43b
    (mov_r32_r32_rex_effect_step 0x100000438 0x41 0xd5 (by decide) (by decide))
    (mov_r32_r32_rex_effect_exact 0x100000438 0x41 0xd5 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 13) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 13,.rip]; simp; exact ne) rfl

theorem at43b [DataModel σ] [StackModel σ] (h : Compiled.Cursor dispatchCode origin s 0x43b) :
    ∃ t, Compiled.Cursor dispatchCode origin t 0x79 ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x79
    (jmp_rel32_effect_step_data 0x10000043b 0xfffffc39 (Nat.lt_of_lt_of_le (by decide) h.wide))
    (jmp_rel32_effect_exact_data 0x10000043b 0xfffffc39 (Nat.lt_of_lt_of_le (by decide) h.wide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem at448 (h : Compiled.Cursor dispatchCode origin s 0x448) :
    ∃ t, Compiled.Cursor dispatchCode origin t 0x44e ∧
      gpr t = setReg (gpr s) 13 0x3 := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x44e
    (mov_r32_imm32_rex_effect_step 0x100000448 0x41 0xbd (by decide) (by decide) 0x3)
    (mov_r32_imm32_rex_effect_exact 0x100000448 0x41 0xbd (by decide) (by decide) 0x3)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 13) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 13,.rip]; simp; exact ne) rfl

theorem at44e (h : Compiled.Cursor dispatchCode origin s 0x44e) :
    ∃ t, Compiled.Cursor dispatchCode origin t 0x451 ∧
      gpr t = setReg (gpr s) 0 ((dword s 13).setWidth 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x451
    (mov_r32_r32_rex_effect_step 0x10000044e 0x44 0xe8 (by decide) (by decide))
    (mov_r32_r32_rex_effect_exact 0x10000044e 0x44 0xe8 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem at451 (h : Compiled.Cursor dispatchCode origin s 0x451) :
    ∃ t, Compiled.Cursor dispatchCode origin t 0x455 ∧
      gpr t = setReg (gpr s) 4 (gpr s 4 + 24) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x455
    (add_r64_imm8_effect_step 0x100000451 0x48 0xc4 0x18 (by decide) (by decide) (by decide))
    (add_r64_imm8_effect_exact 0x100000451 0x48 0xc4 0x18 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 4) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 4,.flags,.rip]; simp; exact ne) rfl

end JobChannel.Controller
