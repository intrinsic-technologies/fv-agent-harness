import Harness.Proofs.ProcessResultsInvalidExit
import Harness.Proofs.ProcessResultsTextLead

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

namespace JobChannel.HTTPS.Agent.ProcessResults
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared
variable {s t u origin : CPU}
open _root_.JobChannel.Harness (text)
open ToolsElf (utfCode utfFound)
open Controller (word32 natWord32 octet_wide)
open Controller.UTF8 (widthAfter Scalar Units)
variable {x y : UInt8} {xs ys rest : Bytes} {pc : Nat}

namespace Invalid

private theorem pc37d (h : ToolsTrace.Cursor utfCode origin s 0x37d) :
    ∃ t, ToolsTrace.Cursor utfCode origin t 0x384 ∧
      gpr t = gpr s ∧ cond t 15 = !decide ((dword s 10).toInt ≤ 239) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x384
    (cmp_r32_imm32_rex_effect_step 0x10000037d 0x41 0xfa 0xef (by decide) (by decide) (by decide))
    (cmp_r32_imm32_rex_effect_exact 0x10000037d 0x41 0xfa 0xef (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl,?_⟩
  have f : CoreTransfer.status t = cmpSpec (dword s 10) 239 := sameFlags e.flags
  rw [CoreTransfer.cond,condHolds_15,f,cmpSpec_ZF,Refine.cmpSpec_lt,Refine.beq_or_toInt_lt]
  rfl

private theorem pc384 (h : ToolsTrace.Cursor utfCode origin s 0x384) :
    ∃ t, ToolsTrace.Cursor utfCode origin t (if cond s 15 then 0x3b1 else 0x386) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 15 then 0x3b1 else 0x386)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000384) (jcc_rel8_effect_step 0x100000384 15 0x2b) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000384) (jcc_rel8_effect_exact 0x100000384 15 0x2b) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 15 then pcAt 0x3b1 else pcAt 0x386) = _
                          cases cond s 15 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

private theorem pc386 (h : ToolsTrace.Cursor utfCode origin s 0x386) :
    ∃ t, ToolsTrace.Cursor utfCode origin t 0x38d ∧
      gpr t = gpr s ∧ cond t 4 = (dword s 10 == 224) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x38d
    (cmp_r32_imm32_rex_effect_step 0x100000386 0x41 0xfa 0xe0 (by decide) (by decide) (by decide))
    (cmp_r32_imm32_rex_effect_exact 0x100000386 0x41 0xfa 0xe0 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl,?_⟩
  have f : CoreTransfer.status t = cmpSpec (dword s 10) 224 := sameFlags e.flags
  rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF]

private theorem pc38d (h : ToolsTrace.Cursor utfCode origin s 0x38d) :
    ∃ t, ToolsTrace.Cursor utfCode origin t (if cond s 4 then 0x3f3 else 0x38f) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 4 then 0x3f3 else 0x38f)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000038d) (jcc_rel8_effect_step 0x10000038d 4 0x64) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000038d) (jcc_rel8_effect_exact 0x10000038d 4 0x64) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x3f3 else pcAt 0x38f) = _
                          cases cond s 4 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

private theorem pc38f (h : ToolsTrace.Cursor utfCode origin s 0x38f) :
    ∃ t, ToolsTrace.Cursor utfCode origin t 0x396 ∧
      gpr t = gpr s ∧ cond t 5 = !(dword s 10 == 237) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x396
    (cmp_r32_imm32_rex_effect_step 0x10000038f 0x41 0xfa 0xed (by decide) (by decide) (by decide))
    (cmp_r32_imm32_rex_effect_exact 0x10000038f 0x41 0xfa 0xed (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl,?_⟩
  have f : CoreTransfer.status t = cmpSpec (dword s 10) 237 := sameFlags e.flags
  rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

private theorem pc396 (h : ToolsTrace.Cursor utfCode origin s 0x396) :
    ∃ t, ToolsTrace.Cursor utfCode origin t (if cond s 5 then 0x3cd else 0x398) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 5 then 0x3cd else 0x398)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000396) (jcc_rel8_effect_step 0x100000396 5 0x35) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000396) (jcc_rel8_effect_exact 0x100000396 5 0x35) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0x3cd else pcAt 0x398) = _
                          cases cond s 5 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

private theorem pc398 (h : ToolsTrace.Cursor utfCode origin s 0x398)
    (read : DataReadable s (gpr s 1 + 0) 1) :
    ∃ t, ToolsTrace.Cursor utfCode origin t 0x39b ∧
      gpr t = gpr s ∧ cond t 7 = !decide ((memLoad s.external (gpr s 1 + 0) 8).toNat ≤ 159) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x39b
    (cmp_m8_imm8_effect_step_data 0x100000398 (.base 1 .none) (by decide) (by decide) (by decide) 0x9f)
    (cmp_m8_imm8_effect_exact_data 0x100000398 (.base 1 .none) (by decide) (by decide) (by decide) 0x9f)
    ⟨h.rip,read⟩ rfl rfl rfl rfl
  refine ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl,?_⟩
  have f : CoreTransfer.status t = cmpSpec (memLoad s.external (gpr s 1 + 0) 8) 159 := sameFlags e.flags
  rw [CoreTransfer.cond,condHolds_7,f,Refine.cmpSpec_CF,cmpSpec_ZF,Refine.toNat_lt_or_beq]
  rfl

private theorem pc39b (h : ToolsTrace.Cursor utfCode origin s 0x39b) :
    ∃ t, ToolsTrace.Cursor utfCode origin t (if cond s 7 then 0x370 else 0x39d) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 7 then 0x370 else 0x39d)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000039b) (jcc_rel8_effect_step 0x10000039b 7 0xd3) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000039b) (jcc_rel8_effect_exact 0x10000039b 7 0xd3) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 7 then pcAt 0x370 else pcAt 0x39d) = _
                          cases cond s 7 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

private theorem pc39d (h : ToolsTrace.Cursor utfCode origin s 0x39d) :
    ∃ t, ToolsTrace.Cursor utfCode origin t 0x3a4 ∧
      gpr t = gpr s ∧ cond t 4 = (dword s 10 == 244) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x3a4
    (cmp_r32_imm32_rex_effect_step 0x10000039d 0x41 0xfa 0xf4 (by decide) (by decide) (by decide))
    (cmp_r32_imm32_rex_effect_exact 0x10000039d 0x41 0xfa 0xf4 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl,?_⟩
  have f : CoreTransfer.status t = cmpSpec (dword s 10) 244 := sameFlags e.flags
  rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF]

private theorem pc3a4 (h : ToolsTrace.Cursor utfCode origin s 0x3a4) :
    ∃ t, ToolsTrace.Cursor utfCode origin t (if cond s 4 then 0x3c8 else 0x3a6) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 4 then 0x3c8 else 0x3a6)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000003a4) (jcc_rel8_effect_step 0x1000003a4 4 0x22) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000003a4) (jcc_rel8_effect_exact 0x1000003a4 4 0x22) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x3c8 else pcAt 0x3a6) = _
                          cases cond s 4 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

private theorem pc3a6 (h : ToolsTrace.Cursor utfCode origin s 0x3a6) :
    ∃ t, ToolsTrace.Cursor utfCode origin t 0x3ad ∧
      gpr t = gpr s ∧ cond t 4 = (dword s 10 == 240) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x3ad
    (cmp_r32_imm32_rex_effect_step 0x1000003a6 0x41 0xfa 0xf0 (by decide) (by decide) (by decide))
    (cmp_r32_imm32_rex_effect_exact 0x1000003a6 0x41 0xfa 0xf0 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl,?_⟩
  have f : CoreTransfer.status t = cmpSpec (dword s 10) 240 := sameFlags e.flags
  rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF]

private theorem pc3ad (h : ToolsTrace.Cursor utfCode origin s 0x3ad) :
    ∃ t, ToolsTrace.Cursor utfCode origin t (if cond s 4 then 0x3ba else 0x3af) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 4 then 0x3ba else 0x3af)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000003ad) (jcc_rel8_effect_step 0x1000003ad 4 0xb) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000003ad) (jcc_rel8_effect_exact 0x1000003ad 4 0xb) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x3ba else pcAt 0x3af) = _
                          cases cond s 4 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

private theorem pc3af (h : ToolsTrace.Cursor utfCode origin s 0x3af) :
    ∃ t, ToolsTrace.Cursor utfCode origin t 0x3cd ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x3cd
    (jmp_rel8_effect_step_data 0x1000003af 0x1c (Nat.lt_of_lt_of_le (by decide) wide))
    (jmp_rel8_effect_exact_data 0x1000003af 0x1c (Nat.lt_of_lt_of_le (by decide) wide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

private theorem pc3b1 (h : ToolsTrace.Cursor utfCode origin s 0x3b1) :
    ∃ t, ToolsTrace.Cursor utfCode origin t 0x3b8 ∧
      gpr t = gpr s ∧ cond t 5 = !(dword s 10 == 240) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x3b8
    (cmp_r32_imm32_rex_effect_step 0x1000003b1 0x41 0xfa 0xf0 (by decide) (by decide) (by decide))
    (cmp_r32_imm32_rex_effect_exact 0x1000003b1 0x41 0xfa 0xf0 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl,?_⟩
  have f : CoreTransfer.status t = cmpSpec (dword s 10) 240 := sameFlags e.flags
  rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

private theorem pc3b8 (h : ToolsTrace.Cursor utfCode origin s 0x3b8) :
    ∃ t, ToolsTrace.Cursor utfCode origin t (if cond s 5 then 0x3bf else 0x3ba) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 5 then 0x3bf else 0x3ba)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000003b8) (jcc_rel8_effect_step 0x1000003b8 5 0x5) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000003b8) (jcc_rel8_effect_exact 0x1000003b8 5 0x5) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0x3bf else pcAt 0x3ba) = _
                          cases cond s 5 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

private theorem pc3ba (h : ToolsTrace.Cursor utfCode origin s 0x3ba)
    (read : DataReadable s (gpr s 1 + 0) 1) :
    ∃ t, ToolsTrace.Cursor utfCode origin t 0x3bd ∧
      gpr t = gpr s ∧ cond t 2 = decide ((memLoad s.external (gpr s 1 + 0) 8).toNat < 144) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x3bd
    (cmp_m8_imm8_effect_step_data 0x1000003ba (.base 1 .none) (by decide) (by decide) (by decide) 0x90)
    (cmp_m8_imm8_effect_exact_data 0x1000003ba (.base 1 .none) (by decide) (by decide) (by decide) 0x90)
    ⟨h.rip,read⟩ rfl rfl rfl rfl
  refine ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl,?_⟩
  have f : CoreTransfer.status t = cmpSpec (memLoad s.external (gpr s 1 + 0) 8) 144 := sameFlags e.flags
  rw [CoreTransfer.cond,condHolds_2,f,Refine.cmpSpec_CF]
  rfl

private theorem pc3bd (h : ToolsTrace.Cursor utfCode origin s 0x3bd) :
    ∃ t, ToolsTrace.Cursor utfCode origin t (if cond s 2 then 0x370 else 0x3bf) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 2 then 0x370 else 0x3bf)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000003bd) (jcc_rel8_effect_step 0x1000003bd 2 0xb1) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000003bd) (jcc_rel8_effect_exact 0x1000003bd 2 0xb1) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 2 then pcAt 0x370 else pcAt 0x3bf) = _
                          cases cond s 2 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

private theorem pc3bf (h : ToolsTrace.Cursor utfCode origin s 0x3bf) :
    ∃ t, ToolsTrace.Cursor utfCode origin t 0x3c6 ∧
      gpr t = gpr s ∧ cond t 5 = !(dword s 10 == 244) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x3c6
    (cmp_r32_imm32_rex_effect_step 0x1000003bf 0x41 0xfa 0xf4 (by decide) (by decide) (by decide))
    (cmp_r32_imm32_rex_effect_exact 0x1000003bf 0x41 0xfa 0xf4 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl,?_⟩
  have f : CoreTransfer.status t = cmpSpec (dword s 10) 244 := sameFlags e.flags
  rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

private theorem pc3c6 (h : ToolsTrace.Cursor utfCode origin s 0x3c6) :
    ∃ t, ToolsTrace.Cursor utfCode origin t (if cond s 5 then 0x3cd else 0x3c8) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 5 then 0x3cd else 0x3c8)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000003c6) (jcc_rel8_effect_step 0x1000003c6 5 0x5) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000003c6) (jcc_rel8_effect_exact 0x1000003c6 5 0x5) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0x3cd else pcAt 0x3c8) = _
                          cases cond s 5 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

private theorem pc3c8 (h : ToolsTrace.Cursor utfCode origin s 0x3c8)
    (read : DataReadable s (gpr s 1 + 0) 1) :
    ∃ t, ToolsTrace.Cursor utfCode origin t 0x3cb ∧
      gpr t = gpr s ∧ cond t 7 = !decide ((memLoad s.external (gpr s 1 + 0) 8).toNat ≤ 143) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x3cb
    (cmp_m8_imm8_effect_step_data 0x1000003c8 (.base 1 .none) (by decide) (by decide) (by decide) 0x8f)
    (cmp_m8_imm8_effect_exact_data 0x1000003c8 (.base 1 .none) (by decide) (by decide) (by decide) 0x8f)
    ⟨h.rip,read⟩ rfl rfl rfl rfl
  refine ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl,?_⟩
  have f : CoreTransfer.status t = cmpSpec (memLoad s.external (gpr s 1 + 0) 8) 143 := sameFlags e.flags
  rw [CoreTransfer.cond,condHolds_7,f,Refine.cmpSpec_CF,cmpSpec_ZF,Refine.toNat_lt_or_beq]
  rfl

private theorem pc3cb (h : ToolsTrace.Cursor utfCode origin s 0x3cb) :
    ∃ t, ToolsTrace.Cursor utfCode origin t (if cond s 7 then 0x370 else 0x3cd) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 7 then 0x370 else 0x3cd)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000003cb) (jcc_rel8_effect_step 0x1000003cb 7 0xa3) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000003cb) (jcc_rel8_effect_exact 0x1000003cb 7 0xa3) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 7 then pcAt 0x370 else pcAt 0x3cd) = _
                          cases cond s 7 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

private theorem pc3f3 (h : ToolsTrace.Cursor utfCode origin s 0x3f3)
    (read : DataReadable s (gpr s 1 + 0) 1) :
    ∃ t, ToolsTrace.Cursor utfCode origin t 0x3f6 ∧
      gpr t = gpr s ∧ cond t 2 = decide ((memLoad s.external (gpr s 1 + 0) 8).toNat < 160) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x3f6
    (cmp_m8_imm8_effect_step_data 0x1000003f3 (.base 1 .none) (by decide) (by decide) (by decide) 0xa0)
    (cmp_m8_imm8_effect_exact_data 0x1000003f3 (.base 1 .none) (by decide) (by decide) (by decide) 0xa0)
    ⟨h.rip,read⟩ rfl rfl rfl rfl
  refine ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl,?_⟩
  have f : CoreTransfer.status t = cmpSpec (memLoad s.external (gpr s 1 + 0) 8) 160 := sameFlags e.flags
  rw [CoreTransfer.cond,condHolds_2,f,Refine.cmpSpec_CF]
  rfl

private theorem pc3f6 (h : ToolsTrace.Cursor utfCode origin s 0x3f6) :
    ∃ t, ToolsTrace.Cursor utfCode origin t (if cond s 2 then 0x370 else 0x3fc) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 2 then 0x370 else 0x3fc)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000003f6) (jcc_rel32_effect_step 0x1000003f6 2 0xffffff74) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000003f6) (jcc_rel32_effect_exact 0x1000003f6 2 0xffffff74) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 2 then pcAt 0x370 else pcAt 0x3fc) = _
                          cases cond s 2 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

private theorem pc3fc (h : ToolsTrace.Cursor utfCode origin s 0x3fc) :
    ∃ t, ToolsTrace.Cursor utfCode origin t 0x403 ∧
      gpr t = gpr s ∧ cond t 4 = (dword s 10 == 244) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x403
    (cmp_r32_imm32_rex_effect_step 0x1000003fc 0x41 0xfa 0xf4 (by decide) (by decide) (by decide))
    (cmp_r32_imm32_rex_effect_exact 0x1000003fc 0x41 0xfa 0xf4 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl,?_⟩
  have f : CoreTransfer.status t = cmpSpec (dword s 10) 244 := sameFlags e.flags
  rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF]

private theorem pc403 (h : ToolsTrace.Cursor utfCode origin s 0x403) :
    ∃ t, ToolsTrace.Cursor utfCode origin t (if cond s 4 then 0x3c8 else 0x405) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 4 then 0x3c8 else 0x405)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000403) (jcc_rel8_effect_step 0x100000403 4 0xc3) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000403) (jcc_rel8_effect_exact 0x100000403 4 0xc3) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x3c8 else pcAt 0x405) = _
                          cases cond s 4 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

private theorem pc405 (h : ToolsTrace.Cursor utfCode origin s 0x405) :
    ∃ t, ToolsTrace.Cursor utfCode origin t 0x40c ∧
      gpr t = gpr s ∧ cond t 5 = !(dword s 10 == 240) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x40c
    (cmp_r32_imm32_rex_effect_step 0x100000405 0x41 0xfa 0xf0 (by decide) (by decide) (by decide))
    (cmp_r32_imm32_rex_effect_exact 0x100000405 0x41 0xfa 0xf0 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl,?_⟩
  have f : CoreTransfer.status t = cmpSpec (dword s 10) 240 := sameFlags e.flags
  rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

private theorem pc40c (h : ToolsTrace.Cursor utfCode origin s 0x40c) :
    ∃ t, ToolsTrace.Cursor utfCode origin t (if cond s 5 then 0x38f else 0x40e) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 5 then 0x38f else 0x40e)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000040c) (jcc_rel8_effect_step 0x10000040c 5 0x81) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000040c) (jcc_rel8_effect_exact 0x10000040c 5 0x81) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0x38f else pcAt 0x40e) = _
                          cases cond s 5 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

private theorem cmpLead : ∀ x : UInt8,
    let b := (x.toBitVec.setWidth 64).setWidth 32
    decide (b.toInt ≤ 239) = decide (x.toNat ≤ 239) ∧
    (b == 224) = decide (x.toNat = 224) ∧ (b == 237) = decide (x.toNat = 237) ∧
    (b == 240) = decide (x.toNat = 240) ∧ (b == 244) = decide (x.toNat = 244) := by decide +kernel

structure Bounds (x y : UInt8) : Prop where
  shortest3 : x.toNat = 224 → 160 ≤ y.toNat
  scalar3 : x.toNat = 237 → y.toNat < 160
  shortest4 : x.toNat = 240 → 144 ≤ y.toNat
  scalar4 : x.toNat = 244 → y.toNat < 144

theorem checkSpecial (h : Continuations origin s 0x37d (y::ys) rest)
    (image : Loaded origin.external) (eq : gpr s 10 = x.toBitVec.setWidth 64)
    (guard : Guard origin s) (flag : octet s 6 = 1) :
    Rejected origin ∨ (Bounds x y ∧ ∃ t, Continuations origin t 0x3cd (y::ys) rest ∧
      gpr t = gpr s) := by
  by_cases done : Rejected origin
  · exact .inl done
  apply Or.inr
  have blocked {a : CPU} (p : ToolsTrace.Cursor utfCode origin a 0x370)
      (r : gpr a = gpr s) : False :=
    done (rejectEarly p (guard.move r) (by rw [octet,r]; exact flag))
  have rd {a : CPU} {i : Nat} (p : ToolsTrace.Cursor utfCode origin a i) (r : gpr a = gpr s) :=
    (h.move p r).byte image
  obtain ⟨sign,c224,c237,c240,c244⟩ := cmpLead x
  obtain ⟨a,pa,ga,fa⟩ := pc37d h.cursor
  obtain ⟨b,pb,gb⟩ := pc384 pa
  have rb := gb.trans ga
  rw [fa,dword,eq,sign] at pb
  by_cases lo : x.toNat ≤ 239
  · rw [decide_eq_true lo] at pb
    obtain ⟨c,pc,gc,fc⟩ := pc386 pb
    obtain ⟨d,pd,gd⟩ := pc38d pc
    have dr := gd.trans (gc.trans rb)
    rw [fc,dword,rb,eq,c224] at pd
    have middle : ∃ e, ToolsTrace.Cursor utfCode origin e 0x38f ∧ gpr e = gpr s ∧
        (x.toNat = 224 → 160 ≤ y.toNat) := by
      by_cases short : x.toNat = 224
      · rw [decide_eq_true short] at pd
        obtain ⟨e,pe,ge,fe⟩ := pc3f3 pd (rd pd dr).1
        obtain ⟨f,pf,gf⟩ := pc3f6 pe
        have fr := gf.trans (ge.trans dr)
        have valid : ¬ y.toBitVec.toNat < 160 := by
          intro bad
          rw [fe,(rd pd dr).2,decide_eq_true bad] at pf
          exact blocked pf fr
        rw [fe,(rd pd dr).2,decide_eq_false valid] at pf
        obtain ⟨g,pg,gg,fg⟩ := pc3fc pf
        obtain ⟨i,pi,gi⟩ := pc403 pg
        have ir := gi.trans (gg.trans fr)
        rw [fg,dword,fr,eq,c244,decide_eq_false (by omega : ¬ x.toNat = 244)] at pi
        obtain ⟨j,pj,gj,fj⟩ := pc405 pi
        obtain ⟨k,pk,gk⟩ := pc40c pj
        rw [fj,dword,ir,eq,c240,decide_eq_false (by omega : ¬ x.toNat = 240)] at pk
        exact ⟨k,pk,gk.trans (gj.trans ir),fun _ => Nat.le_of_not_gt valid⟩
      rw [decide_eq_false short] at pd
      exact ⟨d,pd,dr,fun eq => False.elim (short eq)⟩
    obtain ⟨e,pe,er,lower⟩ := middle
    obtain ⟨f,pf,gf,ff⟩ := pc38f pe
    obtain ⟨g,pg,gg⟩ := pc396 pf
    have gr := gg.trans (gf.trans er)
    rw [ff,dword,er,eq,c237] at pg
    by_cases sur : x.toNat = 237
    · rw [decide_eq_true sur] at pg
      obtain ⟨i,pi,gi,fi⟩ := pc398 pg (rd pg gr).1
      obtain ⟨j,pj,gj⟩ := pc39b pi
      have jr := gj.trans (gi.trans gr)
      have valid : y.toBitVec.toNat ≤ 159 := by
        apply Nat.le_of_not_gt
        intro bad
        rw [fi,(rd pg gr).2,decide_eq_false (Nat.not_le.mpr bad)] at pj
        exact blocked pj jr
      rw [fi,(rd pg gr).2,decide_eq_true valid] at pj
      obtain ⟨k,pk,gk,fk⟩ := pc39d pj
      obtain ⟨l,pl,gl⟩ := pc3a4 pk
      have lr := gl.trans (gk.trans jr)
      rw [fk,dword,jr,eq,c244,decide_eq_false (by omega : ¬ x.toNat = 244)] at pl
      obtain ⟨m,pm,gm,fm⟩ := pc3a6 pl
      obtain ⟨n,pn,gn⟩ := pc3ad pm
      rw [fm,dword,lr,eq,c240,decide_eq_false (by omega : ¬ x.toNat = 240)] at pn
      obtain ⟨t,pt,gt⟩ := pc3af pn
      have r := gt.trans (gn.trans (gm.trans lr))
      change y.toNat ≤ 159 at valid
      exact ⟨⟨lower,by omega,by omega,by omega⟩,t,h.move pt r,r⟩
    rw [decide_eq_false sur] at pg
    exact ⟨⟨lower,by omega,by omega,by omega⟩,g,h.move pg gr,gr⟩
  rw [decide_eq_false lo] at pb
  obtain ⟨c,pc,gc,fc⟩ := pc3b1 pb
  obtain ⟨d,pd,gd⟩ := pc3b8 pc
  have dr := gd.trans (gc.trans rb)
  rw [fc,dword,rb,eq,c240] at pd
  have middle : ∃ e, ToolsTrace.Cursor utfCode origin e 0x3bf ∧ gpr e = gpr s ∧
      (x.toNat = 240 → 144 ≤ y.toNat) := by
    by_cases short : x.toNat = 240
    · rw [decide_eq_true short] at pd
      obtain ⟨e,pe,ge,fe⟩ := pc3ba pd (rd pd dr).1
      obtain ⟨f,pf,gf⟩ := pc3bd pe
      have valid : ¬ y.toBitVec.toNat < 144 := by
        intro bad
        rw [fe,(rd pd dr).2,decide_eq_true bad] at pf
        exact blocked pf (gf.trans (ge.trans dr))
      rw [fe,(rd pd dr).2,decide_eq_false valid] at pf
      exact ⟨f,pf,gf.trans (ge.trans dr),fun _ => Nat.le_of_not_gt valid⟩
    rw [decide_eq_false short] at pd
    exact ⟨d,pd,dr,fun eq => False.elim (short eq)⟩
  obtain ⟨e,pe,er,lower⟩ := middle
  obtain ⟨f,pf,gf,ff⟩ := pc3bf pe
  obtain ⟨g,pg,gg⟩ := pc3c6 pf
  have gr := gg.trans (gf.trans er)
  rw [ff,dword,er,eq,c244] at pg
  by_cases max : x.toNat = 244
  · rw [decide_eq_true max] at pg
    obtain ⟨i,pi,gi,fi⟩ := pc3c8 pg (rd pg gr).1
    obtain ⟨t,pt,gt⟩ := pc3cb pi
    have valid : y.toBitVec.toNat ≤ 143 := by
      apply Nat.le_of_not_gt
      intro bad
      rw [fi,(rd pg gr).2,decide_eq_false (Nat.not_le.mpr bad)] at pt
      exact blocked pt (gt.trans (gi.trans gr))
    rw [fi,(rd pg gr).2,decide_eq_true valid] at pt
    have r := gt.trans (gi.trans gr)
    change y.toNat ≤ 143 at valid
    exact ⟨⟨by omega,by omega,lower,by omega⟩,t,h.move pt r,r⟩
  rw [decide_eq_false max] at pg
  exact ⟨⟨by omega,by omega,lower,by omega⟩,g,h.move pg gr,gr⟩

end Invalid
end JobChannel.HTTPS.Agent.ProcessResults
