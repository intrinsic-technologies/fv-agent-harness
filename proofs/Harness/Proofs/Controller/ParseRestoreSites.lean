import Harness.Proofs.Controller.ParseCode
import X86Proofs.Instructions.Lea.Triple
import X86Proofs.Instructions.Mov.Generated.RM.Triple
import X86Proofs.Instructions.Mov.Triple
import X86Proofs.Instructions.MovLoad.Triple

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

theorem at5d0 [DataModel σ] (h : Compiled.Cursor parseCode origin s 0x5d0)
    (read : DataReadable s (gpr s 5 + (-44#64)) 4) :
    ∃ t, Compiled.Cursor parseCode origin t 0x5d3 ∧
      gpr t = setReg (gpr s) 6 ((memLoad s.external (gpr s 5 + (-44#64)) 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x5d3
    (mov_r32_m32_low_effect_step_data 0x1000005d0 6 (.base 5 (.d8 0xd4)) (by decide) (by decide) (by decide))
    (mov_r32_m32_low_effect_exact_data 0x1000005d0 6 (.base 5 (.d8 0xd4)) (by decide) (by decide) (by decide))
    ⟨h.rip,read⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem at5d3 (h : Compiled.Cursor parseCode origin s 0x5d3) :
    ∃ t, Compiled.Cursor parseCode origin t 0x5da ∧
      gpr t = setReg (gpr s) 11 replyAddr := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x5da
    (lea_r64_effect_step 0x1000005d3 0x4c (by decide) 3 (.rip 0x201a36) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x1000005d3 0x4c (by decide) 3 (.rip 0x201a36) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 11) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 11,.rip]; simp; exact ne) rfl

theorem at5da (h : Compiled.Cursor parseCode origin s 0x5da) :
    ∃ t, Compiled.Cursor parseCode origin t 0x5e1 ∧
      gpr t = setReg (gpr s) 10 itemsAddr := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x5e1
    (lea_r64_effect_step 0x1000005da 0x4c (by decide) 2 (.rip 0x301a2f) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x1000005da 0x4c (by decide) 2 (.rip 0x301a2f) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 10) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 10,.rip]; simp; exact ne) rfl

theorem at5e1 (h : Compiled.Cursor parseCode origin s 0x5e1) :
    ∃ t, Compiled.Cursor parseCode origin t 0x5e4 ∧
      gpr t = setReg (gpr s) 9 (gpr s 12) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x5e4
    (mov_r64_r64_effect_step 0x1000005e1 0x4d 0xe1 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x1000005e1 0x4d 0xe1 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 9) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 9,.rip]; simp; exact ne) rfl

theorem at5e4 [DataModel σ] (h : Compiled.Cursor parseCode origin s 0x5e4)
    (read : DataReadable s (gpr s 5 + (-48#64)) 4) :
    ∃ t, Compiled.Cursor parseCode origin t 0x5e8 ∧
      gpr t = setReg (gpr s) 12 ((memLoad s.external (gpr s 5 + (-48#64)) 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x5e8
    (mov_r32_m32_effect_step_data 0x1000005e4 0x44 (by decide) 4 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))
    (mov_r32_m32_effect_exact_data 0x1000005e4 0x44 (by decide) 4 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))
    ⟨h.rip,read⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 12) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 12,.rip]; simp; exact ne) rfl

theorem at5e8 [DataModel σ] (h : Compiled.Cursor parseCode origin s 0x5e8)
    (read : DataReadable s (gpr s 5 + (-56#64)) 4) :
    ∃ t, Compiled.Cursor parseCode origin t 0x5eb ∧
      gpr t = setReg (gpr s) 7 ((memLoad s.external (gpr s 5 + (-56#64)) 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x5eb
    (mov_r32_m32_low_effect_step_data 0x1000005e8 7 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))
    (mov_r32_m32_low_effect_exact_data 0x1000005e8 7 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))
    ⟨h.rip,read⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

end JobChannel.Controller
