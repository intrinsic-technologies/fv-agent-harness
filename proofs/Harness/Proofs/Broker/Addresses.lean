import Harness.Proofs.Broker.Code
import X86Proofs.Instructions.Branch.Triple
import X86Proofs.Instructions.Lea.Triple
import X86Proofs.Instructions.Mov.Triple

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

theorem at21 (h : Cursor entryCode origin s 0x21) :
    ∃ t, Cursor entryCode origin t 0x28 ∧
      gpr t = setReg (gpr s) 6 0x100003000 := by
  obtain ⟨t,go,e⟩ := exec h 0x28
    (lea_r64_effect_step 0x100000021 0x48 (by decide) 6 (.rip 0x2fd8) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100000021 0x48 (by decide) 6 (.rip 0x2fd8) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem at28 (h : Cursor entryCode origin s 0x28) :
    ∃ t, Cursor entryCode origin t 0x2d ∧
      gpr t = setReg (gpr s) 7 0x4 := by
  obtain ⟨t,go,e⟩ := exec h 0x2d
    (mov_r32_imm32_effect_step 0x100000028 0xbf (by decide) 0x4)
    (mov_r32_imm32_effect_exact 0x100000028 0xbf (by decide) 0x4)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem at2d (h : Cursor entryCode origin s 0x2d) :
    ∃ t, Cursor entryCode origin t 0x32 ∧
      gpr t = setReg (gpr s) 2 0x49 := by
  obtain ⟨t,go,e⟩ := exec h 0x32
    (mov_r32_imm32_effect_step 0x10000002d 0xba (by decide) 0x49)
    (mov_r32_imm32_effect_exact 0x10000002d 0xba (by decide) 0x49)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem at54 (h : Cursor entryCode origin s 0x54) :
    ∃ t, Cursor entryCode origin t 0x5b ∧
      gpr t = setReg (gpr s) 7 0x100003000 := by
  obtain ⟨t,go,e⟩ := exec h 0x5b
    (lea_r64_effect_step 0x100000054 0x48 (by decide) 7 (.rip 0x2fa5) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100000054 0x48 (by decide) 7 (.rip 0x2fa5) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem at5b (h : Cursor entryCode origin s 0x5b) :
    ∃ t, Cursor entryCode origin t 0x60 ∧
      gpr t = setReg (gpr s) 6 0x49 := by
  obtain ⟨t,go,e⟩ := exec h 0x60
    (mov_r32_imm32_effect_step 0x10000005b 0xbe (by decide) 0x49)
    (mov_r32_imm32_effect_exact 0x10000005b 0xbe (by decide) 0x49)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem at65 (h : Cursor entryCode origin s 0x65) :
    ∃ t, Cursor entryCode origin t 0x6c ∧
      gpr t = setReg (gpr s) 7 0x100003050 := by
  obtain ⟨t,go,e⟩ := exec h 0x6c
    (lea_r64_effect_step 0x100000065 0x48 (by decide) 7 (.rip 0x2fe4) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100000065 0x48 (by decide) 7 (.rip 0x2fe4) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem at6c (h : Cursor entryCode origin s 0x6c) :
    ∃ t, Cursor entryCode origin t 0x71 ∧
      gpr t = setReg (gpr s) 6 0x20001a := by
  obtain ⟨t,go,e⟩ := exec h 0x71
    (mov_r32_imm32_effect_step 0x10000006c 0xbe (by decide) 0x20001a)
    (mov_r32_imm32_effect_exact 0x10000006c 0xbe (by decide) 0x20001a)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem at76 (h : Cursor entryCode origin s 0x76) :
    ∃ t, Cursor entryCode origin t 0x78 ∧
      gpr t = setReg (gpr s) 0 ((dword s 3).setWidth 64) := by
  obtain ⟨t,go,e⟩ := exec h 0x78
    (mov_r32_r32_effect_step 0x100000076 0xd8 (by decide))
    (mov_r32_r32_effect_exact 0x100000076 0xd8 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem ata9 (h : Cursor entryCode origin s 0xa9) :
    ∃ t, Cursor entryCode origin t 0xab ∧
      gpr t = setReg (gpr s) 3 ((dword s 0).setWidth 64) := by
  obtain ⟨t,go,e⟩ := exec h 0xab
    (mov_r32_r32_effect_step 0x1000000a9 0xc3 (by decide))
    (mov_r32_r32_effect_exact 0x1000000a9 0xc3 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 3) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 3,.rip]; simp; exact ne) rfl

theorem atab [DataModel σ] [StackModel σ] (h : Cursor entryCode origin s 0xab) :
    ∃ t, Cursor entryCode origin t 0x54 ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := exec h 0x54
    (jmp_rel8_effect_step_data 0x1000000ab 0xa7 (Nat.lt_of_lt_of_le (by decide) h.wide))
    (jmp_rel8_effect_exact_data 0x1000000ab 0xa7 (Nat.lt_of_lt_of_le (by decide) h.wide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

end Binary

end JobChannel.Broker.Linked
