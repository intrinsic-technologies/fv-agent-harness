import Harness.Proofs.Transfer.Code
import X86Proofs.Instructions.Xor.Generated.RR.Triple
import X86Proofs.Instructions.Cmov.Generated.RR.Triple
import X86Proofs.Instructions.Add.Generated.RR.Triple

set_option autoImplicit false
namespace JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate _root_.JobChannel.Harness
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u : X86.State σ}

theorem setBP (h : Here s 0x1) :
    ∃ t, Edit s t 0x4 5 (gpr s 4) := by
  obtain ⟨t,go,e⟩ := one h 0x4
    (mov_r64_r64_effect_step 0x100000b01 0x48 0xe5 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100000b01 0x48 0xe5 (by decide) (by decide)) rfl rfl rfl
  refine ⟨t,go,e.writes,?_⟩
  · intro j ne
    exact e.agrees.agree (.reg j)
      (by change _ ∉ [Component.reg 5,.rip]; simp; exact ne) rfl

theorem remaining (h : Here s 0x4) :
    ∃ t, Edit s t 0x7 8 ((dword s 2).setWidth 64) := by
  obtain ⟨t,go,e⟩ := one h 0x7
    (mov_r32_r32_rex_effect_step 0x100000b04 0x41 0xd0 (by decide) (by decide))
    (mov_r32_r32_rex_effect_exact 0x100000b04 0x41 0xd0 (by decide) (by decide)) rfl rfl rfl
  refine ⟨t,go,e.writes,?_⟩
  · intro j ne
    exact e.agrees.agree (.reg j)
      (by change _ ∉ [Component.reg 8,.rip]; simp; exact ne) rfl

theorem saveFd (h : Here s 0x7) :
    ∃ t, Edit s t 0xa 9 ((dword s 7).setWidth 64) := by
  obtain ⟨t,go,e⟩ := one h 0xa
    (mov_r32_r32_rex_effect_step 0x100000b07 0x41 0xf9 (by decide) (by decide))
    (mov_r32_r32_rex_effect_exact 0x100000b07 0x41 0xf9 (by decide) (by decide)) rfl rfl rfl
  refine ⟨t,go,e.writes,?_⟩
  · intro j ne
    exact e.agrees.agree (.reg j)
      (by change _ ∉ [Component.reg 9,.rip]; simp; exact ne) rfl

theorem cleanFd (h : Here s 0xa) :
    ∃ t, Edit s t 0xc 7 ((dword s 7).setWidth 64) := by
  obtain ⟨t,go,e⟩ := one h 0xc
    (mov_r32_r32_effect_step 0x100000b0a 0xff (by decide))
    (mov_r32_r32_effect_exact 0x100000b0a 0xff (by decide)) rfl rfl rfl
  refine ⟨t,go,e.writes,?_⟩
  · intro j ne
    exact e.agrees.agree (.reg j)
      (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem direction (h : Here s 0xc) :
    ∃ t, Edit s t 0x10 9 ((dword s 9 &&& 0xfffffffd).setWidth 64) := by
  obtain ⟨t,go,e⟩ := one h 0x10
    (and_r32_imm8_rex_effect_step 0x100000b0c 0x41 0xe1 0xfd (by decide) (by decide) (by decide))
    (and_r32_imm8_rex_effect_exact 0x100000b0c 0x41 0xe1 0xfd (by decide) (by decide) (by decide)) rfl rfl rfl
  refine ⟨t,go,e.writes,?_⟩
  · intro j ne
    exact e.agrees.agree (.reg j)
      (by change _ ∉ [Component.reg 9,.flags,.rip]; simp; exact ne) rfl

theorem reset (h : Here s 0x10) :
    ∃ t, Edit s t 0x13 10 ((dword s 10 ^^^ dword s 10).setWidth 64) := by
  obtain ⟨t,go,e⟩ := one h 0x13
    (xor_r32_r32_rex_effect_step 0x100000b10 0x45 0xd2 (by decide) (by decide))
    (xor_r32_r32_rex_effect_exact 0x100000b10 0x45 0xd2 (by decide) (by decide)) rfl rfl rfl
  refine ⟨t,go,e.writes,?_⟩
  · intro j ne
    exact e.agrees.agree (.reg j)
      (by change _ ∉ [Component.reg 10,.flags,.rip]; simp; exact ne) rfl

theorem startRead (h : Here s 0x20) :
    ∃ t, Edit s t 0x22 0 ((dword s 0 ^^^ dword s 0).setWidth 64) := by
  obtain ⟨t,go,e⟩ := one h 0x22
    (xor_r32_r32_effect_step 0x100000b20 0xc0 (by decide))
    (xor_r32_r32_effect_exact 0x100000b20 0xc0 (by decide)) rfl rfl rfl
  refine ⟨t,go,e.writes,?_⟩
  · intro j ne
    exact e.agrees.agree (.reg j)
      (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem copyCount (h : Here s 0x32) :
    ∃ t, Edit s t 0x34 1 ((dword s 0).setWidth 64) ∧ status t = status s := by
  obtain ⟨t,go,e⟩ := one h 0x34
    (mov_r32_r32_effect_step 0x100000b32 0xc1 (by decide))
    (mov_r32_r32_effect_exact 0x100000b32 0xc1 (by decide)) rfl rfl rfl
  refine ⟨t,⟨go,e.writes,?_⟩,?_⟩
  · intro j ne
    exact e.agrees.agree (.reg j)
      (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl
  · exact e.agrees.agree .flags (by change _ ∉ [Component.reg 1,.rip]; decide) rfl

theorem checkedCount (h : Here s 0x34) :
    ∃ t, Edit s t 0x38 1 ((if cond s 5 then dword s 10 else dword s 1).setWidth 64) ∧ status t = status s := by
  obtain ⟨t,go,e⟩ := one h 0x38
    (X86Proofs.Lift.StepEffect.atFlags fun c => (cmov_r32_r32_rex_effect_step 0x100000b34 5 0x41 (by decide) 0xca (by decide) c))
    (X86Proofs.Lift.StepExact.atFlags fun c => (cmov_r32_r32_rex_effect_exact 0x100000b34 5 0x41 (by decide) 0xca (by decide) c)) rfl rfl rfl
  refine ⟨t,⟨go,e.writes,?_⟩,?_⟩
  · intro j ne
    exact e.agrees.agree (.reg j)
      (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl
  · exact e.agrees.agree .flags (by change _ ∉ [Component.reg 1,.rip]; decide) rfl

theorem resetDelta (h : Here s 0x38) :
    ∃ t, Edit s t 0x3e 11 (0) ∧ status t = status s := by
  obtain ⟨t,go,e⟩ := one h 0x3e
    (mov_r32_imm32_rex_effect_step 0x100000b38 0x41 0xbb (by decide) (by decide) 0x0)
    (mov_r32_imm32_rex_effect_exact 0x100000b38 0x41 0xbb (by decide) (by decide) 0x0) rfl rfl rfl
  refine ⟨t,⟨go,e.writes,?_⟩,?_⟩
  · intro j ne
    exact e.agrees.agree (.reg j)
      (by change _ ∉ [Component.reg 11,.rip]; simp; exact ne) rfl
  · exact e.agrees.agree .flags (by change _ ∉ [Component.reg 11,.rip]; decide) rfl

theorem checkedDelta (h : Here s 0x3e) :
    ∃ t, Edit s t 0x42 11 (if cond s 4 then gpr s 0 else gpr s 11) := by
  obtain ⟨t,go,e⟩ := one h 0x42
    (X86Proofs.Lift.StepEffect.atFlags fun c => (cmov_r64_r64_effect_step 0x100000b3e 4 0x4c (by decide) 0xd8 (by decide) c))
    (X86Proofs.Lift.StepExact.atFlags fun c => (cmov_r64_r64_effect_exact 0x100000b3e 4 0x4c (by decide) 0xd8 (by decide) c)) rfl rfl rfl
  refine ⟨t,go,e.writes,?_⟩
  · intro j ne
    exact e.agrees.agree (.reg j)
      (by change _ ∉ [Component.reg 11,.rip]; simp; exact ne) rfl

theorem reduceCount (h : Here s 0x42) :
    ∃ t, Edit s t 0x45 8 ((dword s 8 - dword s 1).setWidth 64) := by
  obtain ⟨t,go,e⟩ := one h 0x45
    (sub_r32_r32_rex_effect_step 0x100000b42 0x41 0xc8 (by decide) (by decide))
    (sub_r32_r32_rex_effect_exact 0x100000b42 0x41 0xc8 (by decide) (by decide)) rfl rfl rfl
  refine ⟨t,go,e.writes,?_⟩
  · intro j ne
    exact e.agrees.agree (.reg j)
      (by change _ ∉ [Component.reg 8,.flags,.rip]; simp; exact ne) rfl

theorem advance (h : Here s 0x45) :
    ∃ t, Edit s t 0x48 6 (gpr s 6 + gpr s 11) := by
  obtain ⟨t,go,e⟩ := one h 0x48
    (add_r64_r64_effect_step 0x100000b45 0x4c 0xde (by decide) (by decide))
    (add_r64_r64_effect_exact 0x100000b45 0x4c 0xde (by decide) (by decide)) rfl rfl rfl
  refine ⟨t,go,e.writes,?_⟩
  · intro j ne
    exact e.agrees.agree (.reg j)
      (by change _ ∉ [Component.reg 6,.flags,.rip]; simp; exact ne) rfl

theorem maximum (h : Here s 0x59) :
    ∃ t, Edit s t 0x5e 2 (4096) ∧ status t = status s := by
  obtain ⟨t,go,e⟩ := one h 0x5e
    (mov_r32_imm32_effect_step 0x100000b59 0xba (by decide) 0x1000)
    (mov_r32_imm32_effect_exact 0x100000b59 0xba (by decide) 0x1000) rfl rfl rfl
  refine ⟨t,⟨go,e.writes,?_⟩,?_⟩
  · intro j ne
    exact e.agrees.agree (.reg j)
      (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl
  · exact e.agrees.agree .flags (by change _ ∉ [Component.reg 2,.rip]; decide) rfl

theorem capCount (h : Here s 0x5e) :
    ∃ t, Edit s t 0x62 2 ((if cond s 2 then dword s 8 else dword s 2).setWidth 64) := by
  obtain ⟨t,go,e⟩ := one h 0x62
    (X86Proofs.Lift.StepEffect.atFlags fun c => (cmov_r32_r32_rex_effect_step 0x100000b5e 2 0x41 (by decide) 0xd0 (by decide) c))
    (X86Proofs.Lift.StepExact.atFlags fun c => (cmov_r32_r32_rex_effect_exact 0x100000b5e 2 0x41 (by decide) 0xd0 (by decide) c)) rfl rfl rfl
  refine ⟨t,go,e.writes,?_⟩
  · intro j ne
    exact e.agrees.agree (.reg j)
      (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem startWrite (h : Here s 0x68) :
    ∃ t, Edit s t 0x6d 0 (1) := by
  obtain ⟨t,go,e⟩ := one h 0x6d
    (mov_r32_imm32_effect_step 0x100000b68 0xb8 (by decide) 0x1)
    (mov_r32_imm32_effect_exact 0x100000b68 0xb8 (by decide) 0x1) rfl rfl rfl
  refine ⟨t,go,e.writes,?_⟩
  · intro j ne
    exact e.agrees.agree (.reg j)
      (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem ioError (h : Here s 0x71) :
    ∃ t, Edit s t 0x77 10 (2) := by
  obtain ⟨t,go,e⟩ := one h 0x77
    (mov_r32_imm32_rex_effect_step 0x100000b71 0x41 0xba (by decide) (by decide) 0x2)
    (mov_r32_imm32_rex_effect_exact 0x100000b71 0x41 0xba (by decide) (by decide) 0x2) rfl rfl rfl
  refine ⟨t,go,e.writes,?_⟩
  · intro j ne
    exact e.agrees.agree (.reg j)
      (by change _ ∉ [Component.reg 10,.rip]; simp; exact ne) rfl

theorem finishCode (h : Here s 0x77) :
    ∃ t, Edit s t 0x7a 0 ((dword s 10).setWidth 64) := by
  obtain ⟨t,go,e⟩ := one h 0x7a
    (mov_r32_r32_rex_effect_step 0x100000b77 0x44 0xd0 (by decide) (by decide))
    (mov_r32_r32_rex_effect_exact 0x100000b77 0x44 0xd0 (by decide) (by decide)) rfl rfl rfl
  refine ⟨t,go,e.writes,?_⟩
  · intro j ne
    exact e.agrees.agree (.reg j)
      (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

end JobChannel.CoreTransfer
