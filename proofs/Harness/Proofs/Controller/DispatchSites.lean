import Harness.Proofs.Controller.DriveCode
import X86Proofs.Instructions.Add.Generated.RR.Triple
import X86Proofs.Instructions.Branch.Triple
import X86Proofs.Instructions.Cmp.Generated.Imm8.Triple
import X86Proofs.Instructions.Lea.Triple
import X86Proofs.Instructions.Mov.Triple
import X86Proofs.Instructions.MovLoad.Triple
import X86Proofs.Instructions.Shl.Generated.R.Triple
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

theorem at2c0 (h : Compiled.Cursor dispatchCode origin s 0x2c0) :
    ∃ t, Compiled.Cursor dispatchCode origin t 0x2c3 ∧
      gpr t = setReg (gpr s) 12 (gpr s 14) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x2c3
    (mov_r64_r64_effect_step 0x1000002c0 0x4d 0xf4 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x1000002c0 0x4d 0xf4 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 12) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 12,.rip]; simp; exact ne) rfl

theorem at2c3 (h : Compiled.Cursor dispatchCode origin s 0x2c3) :
    ∃ t, Compiled.Cursor dispatchCode origin t 0x2c7 ∧
      gpr t = setReg (gpr s) 12 (gpr s 12 <<< 4) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x2c7
    (shl_r64_imm8_effect_step 0x1000002c3 0x49 0xe4 0x4 (by decide) (by decide) (by decide))
    (shl_r64_imm8_effect_exact 0x1000002c3 0x49 0xe4 0x4 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 12) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 12,.flags,.rip]; simp; exact ne) rfl

theorem at2c7 (h : Compiled.Cursor dispatchCode origin s 0x2c7) :
    ∃ t, Compiled.Cursor dispatchCode origin t 0x2ce ∧
      gpr t = setReg (gpr s) 1 itemsAddr := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x2ce
    (lea_r64_effect_step 0x1000002c7 0x48 (by decide) 1 (.rip 0x301d42) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x1000002c7 0x48 (by decide) 1 (.rip 0x301d42) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem at2ce [DataModel σ] (h : Compiled.Cursor dispatchCode origin s 0x2ce)
    (read : DataReadable s (gpr s 12 + (gpr s 1 <<< 0) + 0) 4) :
    ∃ t, Compiled.Cursor dispatchCode origin t 0x2d2 ∧
      gpr t = setReg (gpr s) 0 ((memLoad s.external (gpr s 12 + (gpr s 1 <<< 0) + 0) 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x2d2
    (mov_r32_m32_effect_step_data 0x1000002ce 0x41 (by decide) 0 (.sib 12 (some 1) 0 .none) (by decide) (by decide) (by decide))
    (mov_r32_m32_effect_exact_data 0x1000002ce 0x41 (by decide) 0 (.sib 12 (some 1) 0 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,read⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem at2d2 (h : Compiled.Cursor dispatchCode origin s 0x2d2) :
    ∃ t, Compiled.Cursor dispatchCode origin t 0x2d5 ∧
      gpr t = setReg (gpr s) 15 ((dword s 15 ^^^ dword s 15).setWidth 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x2d5
    (xor_r32_r32_rex_effect_step 0x1000002d2 0x45 0xff (by decide) (by decide))
    (xor_r32_r32_rex_effect_exact 0x1000002d2 0x45 0xff (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 15) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 15,.flags,.rip]; simp; exact ne) rfl

theorem at2d5 (h : Compiled.Cursor dispatchCode origin s 0x2d5) :
    ∃ t, Compiled.Cursor dispatchCode origin t 0x2d8 ∧
      gpr t = gpr s ∧
      cond t 5 = !((dword s 0) == 0x7) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x2d8
    (cmp_r32_imm8_effect_step 0x1000002d5 0xf8 0x7 (by decide) (by decide))
    (cmp_r32_imm8_effect_exact 0x1000002d5 0xf8 0x7 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 0) 0x7 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

theorem at2d8 [DataModel σ] (h : Compiled.Cursor dispatchCode origin s 0x2d8) :
    ∃ t, Compiled.Cursor dispatchCode origin t (if cond s 5 then 0x310 else 0x2da) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := Compiled.exec h (if cond s 5 then 0x310 else 0x2da)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000002d8) (jcc_rel8_effect_step 0x1000002d8 5 0x36) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000002d8) (jcc_rel8_effect_exact 0x1000002d8 5 0x36) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl
    (by change (if cond s 5 then pcAt 0x310 else pcAt 0x2da) = _
        cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem at2da (h : Compiled.Cursor dispatchCode origin s 0x2da) :
    ∃ t, Compiled.Cursor dispatchCode origin t 0x2dd ∧
      gpr t = setReg (gpr s) 12 (gpr s 12 + gpr s 1) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x2dd
    (add_r64_r64_effect_step 0x1000002da 0x49 0xcc (by decide) (by decide))
    (add_r64_r64_effect_exact 0x1000002da 0x49 0xcc (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 12) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 12,.flags,.rip]; simp; exact ne) rfl

theorem at2dd (h : Compiled.Cursor dispatchCode origin s 0x2dd) :
    ∃ t, Compiled.Cursor dispatchCode origin t 0x2e0 ∧
      gpr t = setReg (gpr s) 7 (gpr s 12) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x2e0
    (mov_r64_r64_effect_step 0x1000002dd 0x4c 0xe7 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x1000002dd 0x4c 0xe7 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem at2e0 (h : Compiled.Cursor dispatchCode origin s 0x2e0) :
    ∃ t, Compiled.Cursor dispatchCode origin t 0x2e2 ∧
      gpr t = setReg (gpr s) 6 ((dword s 6 ^^^ dword s 6).setWidth 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x2e2
    (xor_r32_r32_effect_step 0x1000002e0 0xf6 (by decide))
    (xor_r32_r32_effect_exact 0x1000002e0 0xf6 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.flags,.rip]; simp; exact ne) rfl

theorem at2e2 (h : Compiled.Cursor dispatchCode origin s 0x2e2) :
    ∃ t, Compiled.Cursor dispatchCode origin t 0x2e5 ∧
      gpr t = setReg (gpr s) 2 ((dword s 15).setWidth 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x2e5
    (mov_r32_r32_rex_effect_step 0x1000002e2 0x44 0xfa (by decide) (by decide))
    (mov_r32_r32_rex_effect_exact 0x1000002e2 0x44 0xfa (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

end JobChannel.Controller
