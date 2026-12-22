import Harness.Proofs.Controller.UtfCode
import X86Proofs.Instructions.Branch.Triple
import X86Proofs.Instructions.Cmp.Generated.Imm32.Triple
import X86Proofs.Instructions.Cmp.Generated.M8Imm8.Triple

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

theorem ata54 (h : Compiled.Cursor utfCode origin s 0xa54) :
    ∃ t, Compiled.Cursor utfCode origin t 0xa5b ∧
      gpr t = gpr s ∧
      cond t 4 = ((dword s 9) == 0xe0) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0xa5b
    (cmp_r32_imm32_rex_effect_step 0x100000a54 0x41 0xf9 0xe0 (by decide) (by decide) (by decide))
    (cmp_r32_imm32_rex_effect_exact 0x100000a54 0x41 0xf9 0xe0 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 9) 0xe0 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF]

theorem ata5b [DataModel σ] (h : Compiled.Cursor utfCode origin s 0xa5b) :
    ∃ t, Compiled.Cursor utfCode origin t (if cond s 4 then 0xad5 else 0xa5d) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := Compiled.exec h (if cond s 4 then 0xad5 else 0xa5d)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000a5b) (jcc_rel8_effect_step 0x100000a5b 4 0x78) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000a5b) (jcc_rel8_effect_exact 0x100000a5b 4 0x78) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl
    (by change (if cond s 4 then pcAt 0xad5 else pcAt 0xa5d) = _
        cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem ata5d (h : Compiled.Cursor utfCode origin s 0xa5d) :
    ∃ t, Compiled.Cursor utfCode origin t 0xa64 ∧
      gpr t = gpr s ∧
      cond t 5 = !((dword s 9) == 0xed) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0xa64
    (cmp_r32_imm32_rex_effect_step 0x100000a5d 0x41 0xf9 0xed (by decide) (by decide) (by decide))
    (cmp_r32_imm32_rex_effect_exact 0x100000a5d 0x41 0xf9 0xed (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 9) 0xed := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

theorem ata64 [DataModel σ] (h : Compiled.Cursor utfCode origin s 0xa64) :
    ∃ t, Compiled.Cursor utfCode origin t (if cond s 5 then 0xaa3 else 0xa66) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := Compiled.exec h (if cond s 5 then 0xaa3 else 0xa66)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000a64) (jcc_rel8_effect_step 0x100000a64 5 0x3d) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000a64) (jcc_rel8_effect_exact 0x100000a64 5 0x3d) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl
    (by change (if cond s 5 then pcAt 0xaa3 else pcAt 0xa66) = _
        cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem ata66 [DataModel σ] (h : Compiled.Cursor utfCode origin s 0xa66)
    (read : DataReadable s (gpr s 7 + 0) 1) :
    ∃ t, Compiled.Cursor utfCode origin t 0xa69 ∧
      gpr t = gpr s ∧
      cond t 7 = !decide ((memLoad s.external (gpr s 7 + 0) 8).toNat ≤ 0x9f) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0xa69
    (cmp_m8_imm8_effect_step_data 0x100000a66 (.base 7 .none) (by decide) (by decide) (by decide) 0x9f)
    (cmp_m8_imm8_effect_exact_data 0x100000a66 (.base 7 .none) (by decide) (by decide) (by decide) 0x9f)
    ⟨h.rip,read⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (memLoad s.external (gpr s 7 + 0) 8) 0x9f := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_7,f,Refine.cmpSpec_CF,cmpSpec_ZF,Refine.toNat_lt_or_beq]
    rfl

theorem ata69 [DataModel σ] (h : Compiled.Cursor utfCode origin s 0xa69) :
    ∃ t, Compiled.Cursor utfCode origin t (if cond s 7 then 0xa02 else 0xa6b) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := Compiled.exec h (if cond s 7 then 0xa02 else 0xa6b)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000a69) (jcc_rel8_effect_step 0x100000a69 7 0x97) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000a69) (jcc_rel8_effect_exact 0x100000a69 7 0x97) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl
    (by change (if cond s 7 then pcAt 0xa02 else pcAt 0xa6b) = _
        cases cond s 7 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem ata6b (h : Compiled.Cursor utfCode origin s 0xa6b) :
    ∃ t, Compiled.Cursor utfCode origin t 0xa72 ∧
      gpr t = gpr s ∧
      cond t 4 = ((dword s 9) == 0xf4) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0xa72
    (cmp_r32_imm32_rex_effect_step 0x100000a6b 0x41 0xf9 0xf4 (by decide) (by decide) (by decide))
    (cmp_r32_imm32_rex_effect_exact 0x100000a6b 0x41 0xf9 0xf4 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 9) 0xf4 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF]

theorem ata72 [DataModel σ] (h : Compiled.Cursor utfCode origin s 0xa72) :
    ∃ t, Compiled.Cursor utfCode origin t (if cond s 4 then 0xa9a else 0xa74) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := Compiled.exec h (if cond s 4 then 0xa9a else 0xa74)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000a72) (jcc_rel8_effect_step 0x100000a72 4 0x26) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000a72) (jcc_rel8_effect_exact 0x100000a72 4 0x26) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl
    (by change (if cond s 4 then pcAt 0xa9a else pcAt 0xa74) = _
        cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem ata74 (h : Compiled.Cursor utfCode origin s 0xa74) :
    ∃ t, Compiled.Cursor utfCode origin t 0xa7b ∧
      gpr t = gpr s ∧
      cond t 4 = ((dword s 9) == 0xf0) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0xa7b
    (cmp_r32_imm32_rex_effect_step 0x100000a74 0x41 0xf9 0xf0 (by decide) (by decide) (by decide))
    (cmp_r32_imm32_rex_effect_exact 0x100000a74 0x41 0xf9 0xf0 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 9) 0xf0 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF]

theorem ata7b [DataModel σ] (h : Compiled.Cursor utfCode origin s 0xa7b) :
    ∃ t, Compiled.Cursor utfCode origin t (if cond s 4 then 0xa88 else 0xa7d) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := Compiled.exec h (if cond s 4 then 0xa88 else 0xa7d)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000a7b) (jcc_rel8_effect_step 0x100000a7b 4 0xb) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000a7b) (jcc_rel8_effect_exact 0x100000a7b 4 0xb) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl
    (by change (if cond s 4 then pcAt 0xa88 else pcAt 0xa7d) = _
        cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem ata7d [DataModel σ] [StackModel σ] (h : Compiled.Cursor utfCode origin s 0xa7d) :
    ∃ t, Compiled.Cursor utfCode origin t 0xaa3 ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0xaa3
    (jmp_rel8_effect_step_data 0x100000a7d 0x24 (Nat.lt_of_lt_of_le (by decide) h.wide))
    (jmp_rel8_effect_exact_data 0x100000a7d 0x24 (Nat.lt_of_lt_of_le (by decide) h.wide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem atad5 [DataModel σ] (h : Compiled.Cursor utfCode origin s 0xad5)
    (read : DataReadable s (gpr s 7 + 0) 1) :
    ∃ t, Compiled.Cursor utfCode origin t 0xad8 ∧
      gpr t = gpr s ∧
      cond t 2 = decide ((memLoad s.external (gpr s 7 + 0) 8).toNat < 0xa0) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0xad8
    (cmp_m8_imm8_effect_step_data 0x100000ad5 (.base 7 .none) (by decide) (by decide) (by decide) 0xa0)
    (cmp_m8_imm8_effect_exact_data 0x100000ad5 (.base 7 .none) (by decide) (by decide) (by decide) 0xa0)
    ⟨h.rip,read⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (memLoad s.external (gpr s 7 + 0) 8) 0xa0 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_2,f,Refine.cmpSpec_CF]
    rfl

theorem atad8 [DataModel σ] (h : Compiled.Cursor utfCode origin s 0xad8) :
    ∃ t, Compiled.Cursor utfCode origin t (if cond s 2 then 0xa02 else 0xade) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := Compiled.exec h (if cond s 2 then 0xa02 else 0xade)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000ad8) (jcc_rel32_effect_step 0x100000ad8 2 0xffffff24) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000ad8) (jcc_rel32_effect_exact 0x100000ad8 2 0xffffff24) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl
    (by change (if cond s 2 then pcAt 0xa02 else pcAt 0xade) = _
        cases cond s 2 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem atade (h : Compiled.Cursor utfCode origin s 0xade) :
    ∃ t, Compiled.Cursor utfCode origin t 0xae5 ∧
      gpr t = gpr s ∧
      cond t 4 = ((dword s 9) == 0xf4) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0xae5
    (cmp_r32_imm32_rex_effect_step 0x100000ade 0x41 0xf9 0xf4 (by decide) (by decide) (by decide))
    (cmp_r32_imm32_rex_effect_exact 0x100000ade 0x41 0xf9 0xf4 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 9) 0xf4 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF]

theorem atae5 [DataModel σ] (h : Compiled.Cursor utfCode origin s 0xae5) :
    ∃ t, Compiled.Cursor utfCode origin t (if cond s 4 then 0xa9a else 0xae7) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := Compiled.exec h (if cond s 4 then 0xa9a else 0xae7)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000ae5) (jcc_rel8_effect_step 0x100000ae5 4 0xb3) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000ae5) (jcc_rel8_effect_exact 0x100000ae5 4 0xb3) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl
    (by change (if cond s 4 then pcAt 0xa9a else pcAt 0xae7) = _
        cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem atae7 (h : Compiled.Cursor utfCode origin s 0xae7) :
    ∃ t, Compiled.Cursor utfCode origin t 0xaee ∧
      gpr t = gpr s ∧
      cond t 5 = !((dword s 9) == 0xf0) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0xaee
    (cmp_r32_imm32_rex_effect_step 0x100000ae7 0x41 0xf9 0xf0 (by decide) (by decide) (by decide))
    (cmp_r32_imm32_rex_effect_exact 0x100000ae7 0x41 0xf9 0xf0 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 9) 0xf0 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

theorem ataee [DataModel σ] (h : Compiled.Cursor utfCode origin s 0xaee) :
    ∃ t, Compiled.Cursor utfCode origin t (if cond s 5 then 0xa5d else 0xaf4) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := Compiled.exec h (if cond s 5 then 0xa5d else 0xaf4)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000aee) (jcc_rel32_effect_step 0x100000aee 5 0xffffff69) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000aee) (jcc_rel32_effect_exact 0x100000aee 5 0xffffff69) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl
    (by change (if cond s 5 then pcAt 0xa5d else pcAt 0xaf4) = _
        cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

end JobChannel.Controller
