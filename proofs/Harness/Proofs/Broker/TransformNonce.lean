import Harness.Proofs.Broker.CryptoCode
import X86Proofs.Instructions.Branch.Triple
import X86Proofs.Instructions.Cmp.Generated.Imm8.Triple
import X86Proofs.Instructions.Inc.Generated.R.Triple
import X86Proofs.Instructions.Mov.Generated.R8M8.Triple
import X86Proofs.Instructions.Xor.Generated.RR.Triple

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

theorem at26a [DataModel σ] (h : Cursor transformCode origin s 0x26a)
    (read : DataReadable s (gpr s 0 + (gpr s 14 <<< 0) + 0) 1) :
    ∃ t, Cursor transformCode origin t 0x26e ∧
      gpr t = setReg (gpr s) 1 (mergeGPR 8 (memLoad s.external (gpr s 0 + (gpr s 14 <<< 0) + 0) 8) (gpr s 1)) := by
  obtain ⟨t,go,e⟩ := exec h 0x26e
    (mov_r8_m8_rex_effect_step_data 0x10000026a 0x42 (by decide) 1 (.sib 0 (some 14) 0 .none) (by decide) (by decide) (by decide))
    (mov_r8_m8_rex_effect_exact_data 0x10000026a 0x42 (by decide) 1 (.sib 0 (some 14) 0 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,read⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem at272 (h : Cursor transformCode origin s 0x272) :
    ∃ t, Cursor transformCode origin t 0x275 ∧
      gpr t = setReg (gpr s) 0 (gpr s 0 + 1) := by
  obtain ⟨t,go,e⟩ := exec h 0x275
    (inc_r64_effect_step 0x100000272 0x48 0xc0 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x100000272 0x48 0xc0 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem at275 (h : Cursor transformCode origin s 0x275) :
    ∃ t, Cursor transformCode origin t 0x279 ∧
      gpr t = gpr s ∧
      cond t 5 = !((gpr s 0) == 0x6) := by
  obtain ⟨t,go,e⟩ := exec h 0x279
    (cmp_r64_imm8_effect_step 0x100000275 0x48 0xf8 0x6 (by decide) (by decide) (by decide))
    (cmp_r64_imm8_effect_exact 0x100000275 0x48 0xf8 0x6 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (gpr s 0) 0x6 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

theorem at279 [DataModel σ] (h : Cursor transformCode origin s 0x279) :
    ∃ t, Cursor transformCode origin t (if cond s 5 then 0x26a else 0x27b) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := exec h (if cond s 5 then 0x26a else 0x27b)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000279) (jcc_rel8_effect_step 0x100000279 5 0xef) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000279) (jcc_rel8_effect_exact 0x100000279 5 0xef) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl
    (by change (if cond s 5 then pcAt 0x26a else pcAt 0x27b) = _
        cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem at27b (h : Cursor transformCode origin s 0x27b) :
    ∃ t, Cursor transformCode origin t 0x27d ∧
      gpr t = setReg (gpr s) 0 ((dword s 0 ^^^ dword s 0).setWidth 64) := by
  obtain ⟨t,go,e⟩ := exec h 0x27d
    (xor_r32_r32_effect_step 0x10000027b 0xc0 (by decide))
    (xor_r32_r32_effect_exact 0x10000027b 0xc0 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

end Binary

end JobChannel.Broker.Linked
