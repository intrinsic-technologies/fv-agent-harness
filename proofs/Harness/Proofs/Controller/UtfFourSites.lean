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

theorem ata7f (h : Compiled.Cursor utfCode origin s 0xa7f) :
    ∃ t, Compiled.Cursor utfCode origin t 0xa86 ∧
      gpr t = gpr s ∧
      cond t 5 = !((dword s 9) == 0xf0) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0xa86
    (cmp_r32_imm32_rex_effect_step 0x100000a7f 0x41 0xf9 0xf0 (by decide) (by decide) (by decide))
    (cmp_r32_imm32_rex_effect_exact 0x100000a7f 0x41 0xf9 0xf0 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 9) 0xf0 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

theorem ata86 [DataModel σ] (h : Compiled.Cursor utfCode origin s 0xa86) :
    ∃ t, Compiled.Cursor utfCode origin t (if cond s 5 then 0xa91 else 0xa88) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := Compiled.exec h (if cond s 5 then 0xa91 else 0xa88)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000a86) (jcc_rel8_effect_step 0x100000a86 5 0x9) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000a86) (jcc_rel8_effect_exact 0x100000a86 5 0x9) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl
    (by change (if cond s 5 then pcAt 0xa91 else pcAt 0xa88) = _
        cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem ata88 [DataModel σ] (h : Compiled.Cursor utfCode origin s 0xa88)
    (read : DataReadable s (gpr s 7 + 0) 1) :
    ∃ t, Compiled.Cursor utfCode origin t 0xa8b ∧
      gpr t = gpr s ∧
      cond t 2 = decide ((memLoad s.external (gpr s 7 + 0) 8).toNat < 0x90) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0xa8b
    (cmp_m8_imm8_effect_step_data 0x100000a88 (.base 7 .none) (by decide) (by decide) (by decide) 0x90)
    (cmp_m8_imm8_effect_exact_data 0x100000a88 (.base 7 .none) (by decide) (by decide) (by decide) 0x90)
    ⟨h.rip,read⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (memLoad s.external (gpr s 7 + 0) 8) 0x90 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_2,f,Refine.cmpSpec_CF]
    rfl

theorem ata8b [DataModel σ] (h : Compiled.Cursor utfCode origin s 0xa8b) :
    ∃ t, Compiled.Cursor utfCode origin t (if cond s 2 then 0xa02 else 0xa91) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := Compiled.exec h (if cond s 2 then 0xa02 else 0xa91)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000a8b) (jcc_rel32_effect_step 0x100000a8b 2 0xffffff71) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000a8b) (jcc_rel32_effect_exact 0x100000a8b 2 0xffffff71) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl
    (by change (if cond s 2 then pcAt 0xa02 else pcAt 0xa91) = _
        cases cond s 2 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem ata91 (h : Compiled.Cursor utfCode origin s 0xa91) :
    ∃ t, Compiled.Cursor utfCode origin t 0xa98 ∧
      gpr t = gpr s ∧
      cond t 5 = !((dword s 9) == 0xf4) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0xa98
    (cmp_r32_imm32_rex_effect_step 0x100000a91 0x41 0xf9 0xf4 (by decide) (by decide) (by decide))
    (cmp_r32_imm32_rex_effect_exact 0x100000a91 0x41 0xf9 0xf4 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 9) 0xf4 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

theorem ata98 [DataModel σ] (h : Compiled.Cursor utfCode origin s 0xa98) :
    ∃ t, Compiled.Cursor utfCode origin t (if cond s 5 then 0xaa3 else 0xa9a) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := Compiled.exec h (if cond s 5 then 0xaa3 else 0xa9a)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000a98) (jcc_rel8_effect_step 0x100000a98 5 0x9) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000a98) (jcc_rel8_effect_exact 0x100000a98 5 0x9) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl
    (by change (if cond s 5 then pcAt 0xaa3 else pcAt 0xa9a) = _
        cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem ata9a [DataModel σ] (h : Compiled.Cursor utfCode origin s 0xa9a)
    (read : DataReadable s (gpr s 7 + 0) 1) :
    ∃ t, Compiled.Cursor utfCode origin t 0xa9d ∧
      gpr t = gpr s ∧
      cond t 7 = !decide ((memLoad s.external (gpr s 7 + 0) 8).toNat ≤ 0x8f) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0xa9d
    (cmp_m8_imm8_effect_step_data 0x100000a9a (.base 7 .none) (by decide) (by decide) (by decide) 0x8f)
    (cmp_m8_imm8_effect_exact_data 0x100000a9a (.base 7 .none) (by decide) (by decide) (by decide) 0x8f)
    ⟨h.rip,read⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (memLoad s.external (gpr s 7 + 0) 8) 0x8f := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_7,f,Refine.cmpSpec_CF,cmpSpec_ZF,Refine.toNat_lt_or_beq]
    rfl

theorem ata9d [DataModel σ] (h : Compiled.Cursor utfCode origin s 0xa9d) :
    ∃ t, Compiled.Cursor utfCode origin t (if cond s 7 then 0xa02 else 0xaa3) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := Compiled.exec h (if cond s 7 then 0xa02 else 0xaa3)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000a9d) (jcc_rel32_effect_step 0x100000a9d 7 0xffffff5f) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000a9d) (jcc_rel32_effect_exact 0x100000a9d 7 0xffffff5f) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl
    (by change (if cond s 7 then pcAt 0xa02 else pcAt 0xaa3) = _
        cases cond s 7 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

end JobChannel.Controller
