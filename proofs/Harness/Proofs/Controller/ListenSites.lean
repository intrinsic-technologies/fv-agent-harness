import Harness.Proofs.Controller.FirstCode
import X86Proofs.Instructions.Lea.Triple
import X86Proofs.Instructions.Mov.Triple
import X86Proofs.Instructions.Xor.Generated.RR.Triple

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

theorem at133 (h : Compiled.Cursor sendCode origin s 0x133) :
    ∃ t, Compiled.Cursor sendCode origin t 0x135 ∧
      gpr t = setReg (gpr s) 7 ((dword s 7 ^^^ dword s 7).setWidth 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x135
    (xor_r32_r32_effect_step 0x100000133 0xff (by decide))
    (xor_r32_r32_effect_exact 0x100000133 0xff (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.flags,.rip]; simp; exact ne) rfl

theorem at135 (h : Compiled.Cursor sendCode origin s 0x135) :
    ∃ t, Compiled.Cursor sendCode origin t 0x13c ∧
      gpr t = setReg (gpr s) 6 0x100306090 := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x13c
    (lea_r64_effect_step 0x100000135 0x48 (by decide) 6 (.rip 0x305f54) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100000135 0x48 (by decide) 6 (.rip 0x305f54) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem at13c (h : Compiled.Cursor sendCode origin s 0x13c) :
    ∃ t, Compiled.Cursor sendCode origin t 0x141 ∧
      gpr t = setReg (gpr s) 2 0x5 := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x141
    (mov_r32_imm32_effect_step 0x10000013c 0xba (by decide) 0x5)
    (mov_r32_imm32_effect_exact 0x10000013c 0xba (by decide) 0x5)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

end JobChannel.Controller
