import Harness.Proofs.Controller.DriveCode
import X86Proofs.Instructions.Branch.Triple
import X86Proofs.Instructions.Cmp.Generated.Imm32.Triple
import X86Proofs.Instructions.Cmp.Generated.M8Imm8.Triple
import X86Proofs.Instructions.Lea.Triple
import X86Proofs.Instructions.Mov.Triple
import X86Proofs.Instructions.MovLoad.Triple
import X86Proofs.Instructions.Test.Generated.RR.Triple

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

theorem at38d (h : Compiled.Cursor dispatchCode origin s 0x38d) :
    ∃ t, Compiled.Cursor dispatchCode origin t 0x38f ∧
      gpr t = gpr s ∧
      cond t 5 = !(dword s 0 == 0) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x38f
    (test_r32_r32_effect_step 0x10000038d 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x10000038d 0xc0 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have z : (CoreTransfer.status t).ZF = ((dword s 0 &&& dword s 0) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_5,z,BitVec.and_self]

theorem at38f [DataModel σ] (h : Compiled.Cursor dispatchCode origin s 0x38f) :
    ∃ t, Compiled.Cursor dispatchCode origin t (if cond s 5 then 0x3f0 else 0x391) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := Compiled.exec h (if cond s 5 then 0x3f0 else 0x391)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000038f) (jcc_rel8_effect_step 0x10000038f 5 0x5f) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000038f) (jcc_rel8_effect_exact 0x10000038f 5 0x5f) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl
    (by change (if cond s 5 then pcAt 0x3f0 else pcAt 0x391) = _
        cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem at391 (h : Compiled.Cursor dispatchCode origin s 0x391) :
    ∃ t, Compiled.Cursor dispatchCode origin t 0x396 ∧
      gpr t = setReg (gpr s) 7 0x2 := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x396
    (mov_r32_imm32_effect_step 0x100000391 0xbf (by decide) 0x2)
    (mov_r32_imm32_effect_exact 0x100000391 0xbf (by decide) 0x2)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem at396 (h : Compiled.Cursor dispatchCode origin s 0x396) :
    ∃ t, Compiled.Cursor dispatchCode origin t 0x39d ∧
      gpr t = setReg (gpr s) 6 headerAddr := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x39d
    (lea_r64_effect_step 0x100000396 0x48 (by decide) 6 (.rip 0x305cf3) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100000396 0x48 (by decide) 6 (.rip 0x305cf3) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem at39d (h : Compiled.Cursor dispatchCode origin s 0x39d) :
    ∃ t, Compiled.Cursor dispatchCode origin t 0x3a2 ∧
      gpr t = setReg (gpr s) 2 0x5 := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x3a2
    (mov_r32_imm32_effect_step 0x10000039d 0xba (by decide) 0x5)
    (mov_r32_imm32_effect_exact 0x10000039d 0xba (by decide) 0x5)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem at3a7 (h : Compiled.Cursor dispatchCode origin s 0x3a7) :
    ∃ t, Compiled.Cursor dispatchCode origin t 0x3ac ∧
      gpr t = setReg (gpr s) 2 0x2 := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x3ac
    (mov_r32_imm32_effect_step 0x1000003a7 0xba (by decide) 0x2)
    (mov_r32_imm32_effect_exact 0x1000003a7 0xba (by decide) 0x2)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem at3ac (h : Compiled.Cursor dispatchCode origin s 0x3ac) :
    ∃ t, Compiled.Cursor dispatchCode origin t 0x3ae ∧
      gpr t = gpr s ∧
      cond t 5 = !(dword s 0 == 0) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x3ae
    (test_r32_r32_effect_step 0x1000003ac 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x1000003ac 0xc0 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have z : (CoreTransfer.status t).ZF = ((dword s 0 &&& dword s 0) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_5,z,BitVec.and_self]

theorem at3ae [DataModel σ] (h : Compiled.Cursor dispatchCode origin s 0x3ae) :
    ∃ t, Compiled.Cursor dispatchCode origin t (if cond s 5 then 0x3e4 else 0x3b0) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := Compiled.exec h (if cond s 5 then 0x3e4 else 0x3b0)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000003ae) (jcc_rel8_effect_step 0x1000003ae 5 0x34) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000003ae) (jcc_rel8_effect_exact 0x1000003ae 5 0x34) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl
    (by change (if cond s 5 then pcAt 0x3e4 else pcAt 0x3b0) = _
        cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem at3b0 [DataModel σ] (h : Compiled.Cursor dispatchCode origin s 0x3b0)
    (read : DataReadable s (bump headerAddr 1) 4) :
    ∃ t, Compiled.Cursor dispatchCode origin t 0x3b7 ∧
      gpr t = setReg (gpr s) 15 ((memLoad s.external (bump headerAddr 1) 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x3b7
    (mov_r32_m32_effect_step_data 0x1000003b0 0x44 (by decide) 7 (.rip 0x305cda) (by decide) (by decide) (by decide))
    (mov_r32_m32_effect_exact_data 0x1000003b0 0x44 (by decide) 7 (.rip 0x305cda) (by decide) (by decide) (by decide))
    ⟨h.rip,read⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 15) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 15,.rip]; simp; exact ne) rfl

theorem at3b7 [DataModel σ] (h : Compiled.Cursor dispatchCode origin s 0x3b7)
    (read : DataReadable s (headerAddr) 1) :
    ∃ t, Compiled.Cursor dispatchCode origin t 0x3be ∧
      gpr t = gpr s ∧
      cond t 15 = condHolds 15 (cmpSpec (memLoad s.external (headerAddr) 8) 0x81) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x3be
    (cmp_m8_imm8_effect_step_data 0x1000003b7 (.rip 0x305cd2) (by decide) (by decide) (by decide) 0x81)
    (cmp_m8_imm8_effect_exact_data 0x1000003b7 (.rip 0x305cd2) (by decide) (by decide) (by decide) 0x81)
    ⟨h.rip,read⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (memLoad s.external (headerAddr) 8) 0x81 := sameFlags e.flags
    rw [CoreTransfer.cond,f]

theorem at3be (h : Compiled.Cursor dispatchCode origin s 0x3be) :
    ∃ t, Compiled.Cursor dispatchCode origin t 0x3c3 ∧
      gpr t = setReg (gpr s) 2 0x1 ∧
      cond t 15 = cond s 15 := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x3c3
    (mov_r32_imm32_effect_step 0x1000003be 0xba (by decide) 0x1)
    (mov_r32_imm32_effect_exact 0x1000003be 0xba (by decide) 0x1)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · refine written (t := t) (s := s) (d := 2) e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl
  · have f : CoreTransfer.status t = CoreTransfer.status s :=
      e.agrees.agree .flags (by change _ ∉ [Component.reg 2,.rip]; decide) rfl
    rw [CoreTransfer.cond,CoreTransfer.cond,f]

theorem at3c3 [DataModel σ] (h : Compiled.Cursor dispatchCode origin s 0x3c3) :
    ∃ t, Compiled.Cursor dispatchCode origin t (if cond s 15 then 0x3e4 else 0x3c5) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := Compiled.exec h (if cond s 15 then 0x3e4 else 0x3c5)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000003c3) (jcc_rel8_effect_step 0x1000003c3 15 0x1f) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000003c3) (jcc_rel8_effect_exact 0x1000003c3 15 0x1f) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl
    (by change (if cond s 15 then pcAt 0x3e4 else pcAt 0x3c5) = _
        cases cond s 15 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem at3c5 (h : Compiled.Cursor dispatchCode origin s 0x3c5) :
    ∃ t, Compiled.Cursor dispatchCode origin t 0x3cc ∧
      gpr t = gpr s ∧
      cond t 7 = !decide ((dword s 15).toNat ≤ 0x4000) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x3cc
    (cmp_r32_imm32_rex_effect_step 0x1000003c5 0x41 0xff 0x4000 (by decide) (by decide) (by decide))
    (cmp_r32_imm32_rex_effect_exact 0x1000003c5 0x41 0xff 0x4000 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 15) 0x4000 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_7,f,Refine.cmpSpec_CF,cmpSpec_ZF,Refine.toNat_lt_or_beq]
    rfl

theorem at3cc [DataModel σ] (h : Compiled.Cursor dispatchCode origin s 0x3cc) :
    ∃ t, Compiled.Cursor dispatchCode origin t (if cond s 7 then 0x3e4 else 0x3ce) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := Compiled.exec h (if cond s 7 then 0x3e4 else 0x3ce)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000003cc) (jcc_rel8_effect_step 0x1000003cc 7 0x16) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000003cc) (jcc_rel8_effect_exact 0x1000003cc 7 0x16) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl
    (by change (if cond s 7 then pcAt 0x3e4 else pcAt 0x3ce) = _
        cases cond s 7 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

end JobChannel.Controller
