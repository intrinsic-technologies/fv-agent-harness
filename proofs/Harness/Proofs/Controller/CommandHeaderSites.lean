import Harness.Proofs.Controller.DriveCode
import X86Proofs.Instructions.Add.Generated.Imm8.Triple
import X86Proofs.Instructions.Branch.Triple
import X86Proofs.Instructions.Cmp.Generated.Imm8.Triple
import X86Proofs.Instructions.Inc.Generated.R.Triple
import X86Proofs.Instructions.Lea.Triple
import X86Proofs.Instructions.Mov.Triple
import X86Proofs.Instructions.MovLoad.Triple
import X86Proofs.Instructions.NopMem.Triple
import X86Proofs.Instructions.Shr.Generated.Cl.Triple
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

theorem at310 [DataModel σ] (h : Compiled.Cursor dispatchCode origin s 0x310)
    (read : DataReadable s (gpr s 12 + (gpr s 1 <<< 0) + 8) 4) :
    ∃ t, Compiled.Cursor dispatchCode origin t 0x315 ∧
      gpr t = setReg (gpr s) 2 ((memLoad s.external (gpr s 12 + (gpr s 1 <<< 0) + 8) 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x315
    (mov_r32_m32_effect_step_data 0x100000310 0x41 (by decide) 2 (.sib 12 (some 1) 0 (.d8 0x8)) (by decide) (by decide) (by decide))
    (mov_r32_m32_effect_exact_data 0x100000310 0x41 (by decide) 2 (.sib 12 (some 1) 0 (.d8 0x8)) (by decide) (by decide) (by decide))
    ⟨h.rip,read⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem at319 [DataModel σ] (h : Compiled.Cursor dispatchCode origin s 0x319)
    (read : DataReadable s (gpr s 12 + (gpr s 1 <<< 0) + 12) 4) :
    ∃ t, Compiled.Cursor dispatchCode origin t 0x31e ∧
      gpr t = setReg (gpr s) 15 ((memLoad s.external (gpr s 12 + (gpr s 1 <<< 0) + 12) 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x31e
    (mov_r32_m32_effect_step_data 0x100000319 0x45 (by decide) 7 (.sib 12 (some 1) 0 (.d8 0xc)) (by decide) (by decide) (by decide))
    (mov_r32_m32_effect_exact_data 0x100000319 0x45 (by decide) 7 (.sib 12 (some 1) 0 (.d8 0xc)) (by decide) (by decide) (by decide))
    ⟨h.rip,read⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 15) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 15,.rip]; simp; exact ne) rfl

theorem at324 (h : Compiled.Cursor dispatchCode origin s 0x324) :
    ∃ t, Compiled.Cursor dispatchCode origin t 0x32b ∧
      gpr t = setReg (gpr s) 0 (bump headerAddr 1) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x32b
    (lea_r64_effect_step 0x100000324 0x48 (by decide) 0 (.rip 0x305d66) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100000324 0x48 (by decide) 0 (.rip 0x305d66) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem at32b (h : Compiled.Cursor dispatchCode origin s 0x32b) :
    ∃ t, Compiled.Cursor dispatchCode origin t 0x32d ∧
      gpr t = setReg (gpr s) 1 ((dword s 1 ^^^ dword s 1).setWidth 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x32d
    (xor_r32_r32_effect_step 0x10000032b 0xc9 (by decide))
    (xor_r32_r32_effect_exact 0x10000032b 0xc9 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl

theorem at32d (h : Compiled.Cursor dispatchCode origin s 0x32d) :
    ∃ t, Compiled.Cursor dispatchCode origin t 0x330 ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x330
    (nop_m_effect_step 0x10000032d [] (by decide) (by decide) (.base 0 .none) (by decide) (by decide) (by decide))
    (nop_m_effect_exact 0x10000032d [] (by decide) (by decide) (.base 0 .none) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem at330 (h : Compiled.Cursor dispatchCode origin s 0x330) :
    ∃ t, Compiled.Cursor dispatchCode origin t 0x333 ∧
      gpr t = setReg (gpr s) 2 ((dword s 15).setWidth 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x333
    (mov_r32_r32_rex_effect_step 0x100000330 0x44 0xfa (by decide) (by decide))
    (mov_r32_r32_rex_effect_exact 0x100000330 0x44 0xfa (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem at333 (h : Compiled.Cursor dispatchCode origin s 0x333) :
    ∃ t, Compiled.Cursor dispatchCode origin t 0x335 ∧
      gpr t = setReg (gpr s) 2 ((dword s 2 >>> shiftCount 32 (octet s 1)).setWidth 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x335
    (shr_r32_cl_effect_step 0x100000333 0xea (by decide) (by decide))
    (shr_r32_cl_effect_exact 0x100000333 0xea (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.flags,.rip]; simp; exact ne) rfl

theorem at337 (h : Compiled.Cursor dispatchCode origin s 0x337) :
    ∃ t, Compiled.Cursor dispatchCode origin t 0x33b ∧
      gpr t = setReg (gpr s) 1 (gpr s 1 + 8) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x33b
    (add_r64_imm8_effect_step 0x100000337 0x48 0xc1 0x8 (by decide) (by decide) (by decide))
    (add_r64_imm8_effect_exact 0x100000337 0x48 0xc1 0x8 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl

theorem at33b (h : Compiled.Cursor dispatchCode origin s 0x33b) :
    ∃ t, Compiled.Cursor dispatchCode origin t 0x33e ∧
      gpr t = setReg (gpr s) 0 (gpr s 0 + 1) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x33e
    (inc_r64_effect_step 0x10000033b 0x48 0xc0 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x10000033b 0x48 0xc0 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem at33e (h : Compiled.Cursor dispatchCode origin s 0x33e) :
    ∃ t, Compiled.Cursor dispatchCode origin t 0x342 ∧
      gpr t = gpr s ∧
      cond t 5 = !((gpr s 1) == 0x20) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x342
    (cmp_r64_imm8_effect_step 0x10000033e 0x48 0xf9 0x20 (by decide) (by decide) (by decide))
    (cmp_r64_imm8_effect_exact 0x10000033e 0x48 0xf9 0x20 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (gpr s 1) 0x20 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

theorem at342 [DataModel σ] (h : Compiled.Cursor dispatchCode origin s 0x342) :
    ∃ t, Compiled.Cursor dispatchCode origin t (if cond s 5 then 0x330 else 0x344) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := Compiled.exec h (if cond s 5 then 0x330 else 0x344)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000342) (jcc_rel8_effect_step 0x100000342 5 0xec) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000342) (jcc_rel8_effect_exact 0x100000342 5 0xec) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl
    (by change (if cond s 5 then pcAt 0x330 else pcAt 0x344) = _
        cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

end JobChannel.Controller
