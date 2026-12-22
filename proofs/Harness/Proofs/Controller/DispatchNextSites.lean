import Harness.Proofs.Controller.DriveCode
import X86Proofs.Instructions.Branch.Triple
import X86Proofs.Instructions.Cmp.Generated.RR.Triple
import X86Proofs.Instructions.Inc.Generated.R.Triple
import X86Proofs.Instructions.Lea.Triple
import X86Proofs.Instructions.Mov.Triple
import X86Proofs.Instructions.Movzx.Generated.RM8.Triple
import X86Proofs.Instructions.Test.Generated.R8.Triple
import X86Proofs.Instructions.Test.Generated.RR.Triple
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

theorem at3f5 (h : Compiled.Cursor dispatchCode origin s 0x3f5) :
    ∃ t, Compiled.Cursor dispatchCode origin t 0x3f8 ∧
      gpr t = setReg (gpr s) 14 (gpr s 14 + 1) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x3f8
    (inc_r64_effect_step 0x1000003f5 0x49 0xc6 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x1000003f5 0x49 0xc6 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 14) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 14,.flags,.rip]; simp; exact ne) rfl

theorem at3f8 [DataModel σ] (h : Compiled.Cursor dispatchCode origin s 0x3f8)
    (read : DataReadable s (replyAddr) 1) :
    ∃ t, Compiled.Cursor dispatchCode origin t 0x3ff ∧
      gpr t = setReg (gpr s) 0 ((memLoad s.external (replyAddr) 8).setWidth 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x3ff
    (movzx_r32_m8_effect_step_data 0x1000003f8 0 (.rip 0x201c11) (by decide) (by decide) (by decide))
    (movzx_r32_m8_effect_exact_data 0x1000003f8 0 (.rip 0x201c11) (by decide) (by decide) (by decide))
    ⟨h.rip,read⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem at3ff (h : Compiled.Cursor dispatchCode origin s 0x3ff) :
    ∃ t, Compiled.Cursor dispatchCode origin t 0x402 ∧
      gpr t = setReg (gpr s) 13 ((dword s 2).setWidth 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x402
    (mov_r32_r32_rex_effect_step 0x1000003ff 0x41 0xd5 (by decide) (by decide))
    (mov_r32_r32_rex_effect_exact 0x1000003ff 0x41 0xd5 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 13) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 13,.rip]; simp; exact ne) rfl

theorem at402 (h : Compiled.Cursor dispatchCode origin s 0x402) :
    ∃ t, Compiled.Cursor dispatchCode origin t 0x405 ∧
      gpr t = gpr s ∧
      cond t 2 = decide ((gpr s 14).toNat < (gpr s 0).toNat) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x405
    (cmp_r64_r64_effect_step 0x100000402 0x49 0xc6 (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x100000402 0x49 0xc6 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (gpr s 14) (gpr s 0) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_2,f,Refine.cmpSpec_CF]

theorem at405 [DataModel σ] (h : Compiled.Cursor dispatchCode origin s 0x405) :
    ∃ t, Compiled.Cursor dispatchCode origin t (if cond s 2 then 0x2c0 else 0x40b) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := Compiled.exec h (if cond s 2 then 0x2c0 else 0x40b)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000405) (jcc_rel32_effect_step 0x100000405 2 0xfffffeb5) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000405) (jcc_rel32_effect_exact 0x100000405 2 0xfffffeb5) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl
    (by change (if cond s 2 then pcAt 0x2c0 else pcAt 0x40b) = _
        cases cond s 2 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem at40b [DataModel σ] [StackModel σ] (h : Compiled.Cursor dispatchCode origin s 0x40b) :
    ∃ t, Compiled.Cursor dispatchCode origin t 0x438 ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x438
    (jmp_rel8_effect_step_data 0x10000040b 0x2b (Nat.lt_of_lt_of_le (by decide) h.wide))
    (jmp_rel8_effect_exact_data 0x10000040b 0x2b (Nat.lt_of_lt_of_le (by decide) h.wide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem at40d (h : Compiled.Cursor dispatchCode origin s 0x40d) :
    ∃ t, Compiled.Cursor dispatchCode origin t 0x414 ∧
      gpr t = setReg (gpr s) 7 resultAddr := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x414
    (lea_r64_effect_step 0x10000040d 0x48 (by decide) 7 (.rip 0x301c7c) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x10000040d 0x48 (by decide) 7 (.rip 0x301c7c) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem at414 (h : Compiled.Cursor dispatchCode origin s 0x414) :
    ∃ t, Compiled.Cursor dispatchCode origin t 0x417 ∧
      gpr t = setReg (gpr s) 6 ((dword s 15).setWidth 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x417
    (mov_r32_r32_rex_effect_step 0x100000414 0x44 0xfe (by decide) (by decide))
    (mov_r32_r32_rex_effect_exact 0x100000414 0x44 0xfe (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem at41c (h : Compiled.Cursor dispatchCode origin s 0x41c) :
    ∃ t, Compiled.Cursor dispatchCode origin t 0x41e ∧
      gpr t = gpr s ∧
      cond t 5 = !(dword s 0 == 0) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x41e
    (test_r32_r32_effect_step 0x10000041c 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x10000041c 0xc0 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have z : (CoreTransfer.status t).ZF = ((dword s 0 &&& dword s 0) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_5,z,BitVec.and_self]

theorem at41e (h : Compiled.Cursor dispatchCode origin s 0x41e) :
    ∃ t, Compiled.Cursor dispatchCode origin t 0x425 ∧
      gpr t = setReg (gpr s) 1 itemsAddr ∧
      cond t 5 = cond s 5 := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x425
    (lea_r64_effect_step 0x10000041e 0x48 (by decide) 1 (.rip 0x301beb) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x10000041e 0x48 (by decide) 1 (.rip 0x301beb) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · refine written (t := t) (s := s) (d := 1) e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl
  · have f : CoreTransfer.status t = CoreTransfer.status s :=
      e.agrees.agree .flags (by change _ ∉ [Component.reg 1,.rip]; decide) rfl
    rw [CoreTransfer.cond,CoreTransfer.cond,f]

theorem at425 [DataModel σ] (h : Compiled.Cursor dispatchCode origin s 0x425) :
    ∃ t, Compiled.Cursor dispatchCode origin t (if cond s 5 then 0x2da else 0x42b) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := Compiled.exec h (if cond s 5 then 0x2da else 0x42b)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000425) (jcc_rel32_effect_step 0x100000425 5 0xfffffeaf) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000425) (jcc_rel32_effect_exact 0x100000425 5 0xfffffeaf) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl
    (by change (if cond s 5 then pcAt 0x2da else pcAt 0x42b) = _
        cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem at42b (h : Compiled.Cursor dispatchCode origin s 0x42b) :
    ∃ t, Compiled.Cursor dispatchCode origin t 0x430 ∧
      gpr t = setReg (gpr s) 2 0x1 := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x430
    (mov_r32_imm32_effect_step 0x10000042b 0xba (by decide) 0x1)
    (mov_r32_imm32_effect_exact 0x10000042b 0xba (by decide) 0x1)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem at430 (h : Compiled.Cursor dispatchCode origin s 0x430) :
    ∃ t, Compiled.Cursor dispatchCode origin t 0x433 ∧
      gpr t = setReg (gpr s) 15 ((dword s 15 ^^^ dword s 15).setWidth 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x433
    (xor_r32_r32_rex_effect_step 0x100000430 0x45 0xff (by decide) (by decide))
    (xor_r32_r32_rex_effect_exact 0x100000430 0x45 0xff (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 15) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 15,.flags,.rip]; simp; exact ne) rfl

theorem at433 (h : Compiled.Cursor dispatchCode origin s 0x433) :
    ∃ t, Compiled.Cursor dispatchCode origin t 0x436 ∧
      gpr t = gpr s ∧
      cond t 5 = !(octet s 15 == 0) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x436
    (test_r8_r8_rex_effect_step 0x100000433 0x45 0xff (by decide) (by decide))
    (test_r8_r8_rex_effect_exact 0x100000433 0x45 0xff (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have z : (CoreTransfer.status t).ZF = ((octet s 15 &&& octet s 15) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_5,z,BitVec.and_self]

theorem at436 [DataModel σ] (h : Compiled.Cursor dispatchCode origin s 0x436) :
    ∃ t, Compiled.Cursor dispatchCode origin t (if cond s 5 then 0x3f5 else 0x438) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := Compiled.exec h (if cond s 5 then 0x3f5 else 0x438)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000436) (jcc_rel8_effect_step 0x100000436 5 0xbd) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000436) (jcc_rel8_effect_exact 0x100000436 5 0xbd) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl
    (by change (if cond s 5 then pcAt 0x3f5 else pcAt 0x438) = _
        cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

end JobChannel.Controller
