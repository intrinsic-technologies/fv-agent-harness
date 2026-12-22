import Harness.Proofs.Controller.DriveCode
import X86Proofs.Instructions.Branch.Triple
import X86Proofs.Instructions.Cmp.Generated.Imm8.Triple
import X86Proofs.Instructions.Cmp.Generated.M8Imm8.Triple
import X86Proofs.Instructions.Mov.Triple
import X86Proofs.Instructions.Setcc.Generated.R8.Triple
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

theorem at1c6 (h : Compiled.Cursor dispatchCode origin s 0x1c6) :
    ∃ t, Compiled.Cursor dispatchCode origin t 0x1c9 ∧
      gpr t = gpr s ∧
      cond t 3 = !decide ((dword s 0).toNat < 0x2) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x1c9
    (cmp_r32_imm8_effect_step 0x1000001c6 0xf8 0x2 (by decide) (by decide))
    (cmp_r32_imm8_effect_exact 0x1000001c6 0xf8 0x2 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 0) 0x2 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_3,f,Refine.cmpSpec_CF]
    rfl

theorem at1c9 [DataModel σ] (h : Compiled.Cursor dispatchCode origin s 0x1c9) :
    ∃ t, Compiled.Cursor dispatchCode origin t (if cond s 3 then 0x1d6 else 0x1cb) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := Compiled.exec h (if cond s 3 then 0x1d6 else 0x1cb)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000001c9) (jcc_rel8_effect_step 0x1000001c9 3 0xb) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000001c9) (jcc_rel8_effect_exact 0x1000001c9 3 0xb) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl
    (by change (if cond s 3 then pcAt 0x1d6 else pcAt 0x1cb) = _
        cases cond s 3 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem at1cb (h : Compiled.Cursor dispatchCode origin s 0x1cb) :
    ∃ t, Compiled.Cursor dispatchCode origin t 0x1ce ∧
      gpr t = setReg (gpr s) 13 ((dword s 0).setWidth 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x1ce
    (mov_r32_r32_rex_effect_step 0x1000001cb 0x41 0xc5 (by decide) (by decide))
    (mov_r32_r32_rex_effect_exact 0x1000001cb 0x41 0xc5 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 13) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 13,.rip]; simp; exact ne) rfl

theorem at1ce (h : Compiled.Cursor dispatchCode origin s 0x1ce) :
    ∃ t, Compiled.Cursor dispatchCode origin t 0x1d1 ∧
      gpr t = setReg (gpr s) 15 ((dword s 15 ^^^ dword s 15).setWidth 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x1d1
    (xor_r32_r32_rex_effect_step 0x1000001ce 0x45 0xff (by decide) (by decide))
    (xor_r32_r32_rex_effect_exact 0x1000001ce 0x45 0xff (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 15) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 15,.flags,.rip]; simp; exact ne) rfl

theorem at1d1 [DataModel σ] [StackModel σ] (h : Compiled.Cursor dispatchCode origin s 0x1d1) :
    ∃ t, Compiled.Cursor dispatchCode origin t 0x79 ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x79
    (jmp_rel32_effect_step_data 0x1000001d1 0xfffffea3 (Nat.lt_of_lt_of_le (by decide) h.wide))
    (jmp_rel32_effect_exact_data 0x1000001d1 0xfffffea3 (Nat.lt_of_lt_of_le (by decide) h.wide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem at1d6 (h : Compiled.Cursor dispatchCode origin s 0x1d6) :
    ∃ t, Compiled.Cursor dispatchCode origin t 0x1d9 ∧
      gpr t = gpr s ∧
      cond t 2 = decide ((dword s 3).toNat < 0x5) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x1d9
    (cmp_r32_imm8_effect_step 0x1000001d6 0xfb 0x5 (by decide) (by decide))
    (cmp_r32_imm8_effect_exact 0x1000001d6 0xfb 0x5 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 3) 0x5 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_2,f,Refine.cmpSpec_CF]
    rfl

theorem at1d9 [DataModel σ] (h : Compiled.Cursor dispatchCode origin s 0x1d9) :
    ∃ t, Compiled.Cursor dispatchCode origin t (if cond s 2 then 0x70 else 0x1df) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := Compiled.exec h (if cond s 2 then 0x70 else 0x1df)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000001d9) (jcc_rel32_effect_step 0x1000001d9 2 0xfffffe91) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000001d9) (jcc_rel32_effect_exact 0x1000001d9 2 0xfffffe91) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl
    (by change (if cond s 2 then pcAt 0x70 else pcAt 0x1df) = _
        cases cond s 2 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem at1df [DataModel σ] (h : Compiled.Cursor dispatchCode origin s 0x1df)
    (read : DataReadable s (replyAddr) 1) :
    ∃ t, Compiled.Cursor dispatchCode origin t 0x1e6 ∧
      gpr t = gpr s ∧
      cond t 5 = !((memLoad s.external (replyAddr) 8) == 0x0) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x1e6
    (cmp_m8_imm8_effect_step_data 0x1000001df (.rip 0x201e2a) (by decide) (by decide) (by decide) 0x0)
    (cmp_m8_imm8_effect_exact_data 0x1000001df (.rip 0x201e2a) (by decide) (by decide) (by decide) 0x0)
    ⟨h.rip,read⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (memLoad s.external (replyAddr) 8) 0x0 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

theorem at1e6 (h : Compiled.Cursor dispatchCode origin s 0x1e6) :
    ∃ t, Compiled.Cursor dispatchCode origin t 0x1e9 ∧
      gpr t = setReg (gpr s) 0 (mergeGPR 8 (if cond s 5 then 1 else 0) (gpr s 0)) ∧
      cond t 4 = cond s 4 := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x1e9
    (X86Proofs.Lift.StepEffect.atFlags fun c => (setcc_r8_effect_step 0x1000001e6 5 0xc0 (by decide) (by decide) c))
    (X86Proofs.Lift.StepExact.atFlags fun c => (setcc_r8_effect_exact 0x1000001e6 5 0xc0 (by decide) (by decide) c))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · refine written (t := t) (s := s) (d := 0) e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl
  · have f : CoreTransfer.status t = CoreTransfer.status s :=
      e.agrees.agree .flags (by change _ ∉ [Component.reg 0,.rip]; decide) rfl
    rw [CoreTransfer.cond,CoreTransfer.cond,f]

theorem at1e9 [DataModel σ] (h : Compiled.Cursor dispatchCode origin s 0x1e9) :
    ∃ t, Compiled.Cursor dispatchCode origin t (if cond s 4 then 0x262 else 0x1eb) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := Compiled.exec h (if cond s 4 then 0x262 else 0x1eb)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000001e9) (jcc_rel8_effect_step 0x1000001e9 4 0x77) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000001e9) (jcc_rel8_effect_exact 0x1000001e9 4 0x77) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl
    (by change (if cond s 4 then pcAt 0x262 else pcAt 0x1eb) = _
        cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem at1ee (h : Compiled.Cursor dispatchCode origin s 0x1ee) :
    ∃ t, Compiled.Cursor dispatchCode origin t 0x1f1 ∧
      gpr t = setReg (gpr s) 7 (gpr s 14) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x1f1
    (mov_r64_r64_effect_step 0x1000001ee 0x4c 0xf7 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x1000001ee 0x4c 0xf7 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem at1f1 (h : Compiled.Cursor dispatchCode origin s 0x1f1) :
    ∃ t, Compiled.Cursor dispatchCode origin t 0x1f6 ∧
      gpr t = setReg (gpr s) 6 0x1 := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x1f6
    (mov_r32_imm32_effect_step 0x1000001f1 0xbe (by decide) 0x1)
    (mov_r32_imm32_effect_exact 0x1000001f1 0xbe (by decide) 0x1)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem at1f6 (h : Compiled.Cursor dispatchCode origin s 0x1f6) :
    ∃ t, Compiled.Cursor dispatchCode origin t 0x1f8 ∧
      gpr t = setReg (gpr s) 2 ((dword s 2 ^^^ dword s 2).setWidth 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x1f8
    (xor_r32_r32_effect_step 0x1000001f6 0xd2 (by decide))
    (xor_r32_r32_effect_exact 0x1000001f6 0xd2 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.flags,.rip]; simp; exact ne) rfl

theorem at1fd (h : Compiled.Cursor dispatchCode origin s 0x1fd) :
    ∃ t, Compiled.Cursor dispatchCode origin t 0x203 ∧
      gpr t = setReg (gpr s) 13 0x3 := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x203
    (mov_r32_imm32_rex_effect_step 0x1000001fd 0x41 0xbd (by decide) (by decide) 0x3)
    (mov_r32_imm32_rex_effect_exact 0x1000001fd 0x41 0xbd (by decide) (by decide) 0x3)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 13) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 13,.rip]; simp; exact ne) rfl

end JobChannel.Controller
