import Harness.Proofs.Controller.UtfCode
import X86Proofs.Instructions.Branch.Triple
import X86Proofs.Instructions.Cmp.Generated.R8Imm8.Triple
import X86Proofs.Instructions.Dec.Generated.R.Triple
import X86Proofs.Instructions.Inc.Generated.R.Triple
import X86Proofs.Instructions.Lea.Generated.RM.Triple
import X86Proofs.Instructions.Mov.Generated.R8Imm8.Triple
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

theorem at9f1 (h : Compiled.Cursor utfCode origin s 0x9f1) :
    ∃ t, Compiled.Cursor utfCode origin t 0x9f4 ∧
      gpr t = setReg (gpr s) 5 (gpr s 4) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x9f4
    (mov_r64_r64_effect_step 0x1000009f1 0x48 0xe5 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x1000009f1 0x48 0xe5 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 5) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 5,.rip]; simp; exact ne) rfl

theorem at9f4 (h : Compiled.Cursor utfCode origin s 0x9f4) :
    ∃ t, Compiled.Cursor utfCode origin t 0x9f9 ∧
      gpr t = setReg (gpr s) 0 0x1 := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x9f9
    (mov_r32_imm32_effect_step 0x1000009f4 0xb8 (by decide) 0x1)
    (mov_r32_imm32_effect_exact 0x1000009f4 0xb8 (by decide) 0x1)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem at9f9 [DataModel σ] [StackModel σ] (h : Compiled.Cursor utfCode origin s 0x9f9) :
    ∃ t, Compiled.Cursor utfCode origin t 0xa0a ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0xa0a
    (jmp_rel8_effect_step_data 0x1000009f9 0xf (Nat.lt_of_lt_of_le (by decide) h.wide))
    (jmp_rel8_effect_exact_data 0x1000009f9 0xf (Nat.lt_of_lt_of_le (by decide) h.wide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem ata00 (h : Compiled.Cursor utfCode origin s 0xa00) :
    ∃ t, Compiled.Cursor utfCode origin t 0xa02 ∧
      gpr t = setReg (gpr s) 1 ((dword s 1 ^^^ dword s 1).setWidth 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0xa02
    (xor_r32_r32_effect_step 0x100000a00 0xc9 (by decide))
    (xor_r32_r32_effect_exact 0x100000a00 0xc9 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl

theorem ata02 (h : Compiled.Cursor utfCode origin s 0xa02) :
    ∃ t, Compiled.Cursor utfCode origin t 0xa04 ∧
      gpr t = gpr s ∧
      cond t 5 = !(octet s 1 == 0) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0xa04
    (test_r8_r8_effect_step 0x100000a02 0xc9 (by decide) (by decide) (by decide))
    (test_r8_r8_effect_exact 0x100000a02 0xc9 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have z : (CoreTransfer.status t).ZF = ((octet s 1 &&& octet s 1) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_5,z,BitVec.and_self]

theorem ata04 [DataModel σ] (h : Compiled.Cursor utfCode origin s 0xa04) :
    ∃ t, Compiled.Cursor utfCode origin t (if cond s 5 then 0xaf6 else 0xa0a) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := Compiled.exec h (if cond s 5 then 0xaf6 else 0xa0a)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000a04) (jcc_rel32_effect_step 0x100000a04 5 0xec) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000a04) (jcc_rel32_effect_exact 0x100000a04 5 0xec) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl
    (by change (if cond s 5 then pcAt 0xaf6 else pcAt 0xa0a) = _
        cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem ata0a (h : Compiled.Cursor utfCode origin s 0xa0a) :
    ∃ t, Compiled.Cursor utfCode origin t 0xa0c ∧
      gpr t = gpr s ∧
      cond t 4 = (dword s 6 == 0) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0xa0c
    (test_r32_r32_effect_step 0x100000a0a 0xf6 (by decide))
    (test_r32_r32_effect_exact 0x100000a0a 0xf6 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have z : (CoreTransfer.status t).ZF = ((dword s 6 &&& dword s 6) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,z,BitVec.and_self]

theorem ata0c [DataModel σ] (h : Compiled.Cursor utfCode origin s 0xa0c) :
    ∃ t, Compiled.Cursor utfCode origin t (if cond s 4 then 0xaf8 else 0xa12) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := Compiled.exec h (if cond s 4 then 0xaf8 else 0xa12)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000a0c) (jcc_rel32_effect_step 0x100000a0c 4 0xe6) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000a0c) (jcc_rel32_effect_exact 0x100000a0c 4 0xe6) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl
    (by change (if cond s 4 then pcAt 0xaf8 else pcAt 0xa12) = _
        cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem ata12 [DataModel σ] (h : Compiled.Cursor utfCode origin s 0xa12)
    (read : DataReadable s (gpr s 7 + 0) 1) :
    ∃ t, Compiled.Cursor utfCode origin t 0xa16 ∧
      gpr t = setReg (gpr s) 9 ((memLoad s.external (gpr s 7 + 0) 8).setWidth 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0xa16
    (movzx_r32_m8_rex_effect_step_data 0x100000a12 0x44 (by decide) 1 (.base 7 .none) (by decide) (by decide) (by decide))
    (movzx_r32_m8_rex_effect_exact_data 0x100000a12 0x44 (by decide) 1 (.base 7 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,read⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 9) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 9,.rip]; simp; exact ne) rfl

theorem ata16 (h : Compiled.Cursor utfCode origin s 0xa16) :
    ∃ t, Compiled.Cursor utfCode origin t 0xa19 ∧
      gpr t = setReg (gpr s) 7 (gpr s 7 + 1) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0xa19
    (inc_r64_effect_step 0x100000a16 0x48 0xc7 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x100000a16 0x48 0xc7 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.flags,.rip]; simp; exact ne) rfl

theorem ata19 (h : Compiled.Cursor utfCode origin s 0xa19) :
    ∃ t, Compiled.Cursor utfCode origin t 0xa1b ∧
      gpr t = setReg (gpr s) 6 ((dword s 6 - 1).setWidth 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0xa1b
    (dec_r32_effect_step 0x100000a19 0xce (by decide) (by decide))
    (dec_r32_effect_exact 0x100000a19 0xce (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.flags,.rip]; simp; exact ne) rfl

theorem ata1b (h : Compiled.Cursor utfCode origin s 0xa1b) :
    ∃ t, Compiled.Cursor utfCode origin t 0xa1d ∧
      gpr t = setReg (gpr s) 1 (mergeGPR 8 1 (gpr s 1)) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0xa1d
    (mov_r8_imm8_effect_step 0x100000a1b 0xb1 (by decide) 0x1)
    (mov_r8_imm8_effect_exact 0x100000a1b 0xb1 (by decide) 0x1)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem ata1d (h : Compiled.Cursor utfCode origin s 0xa1d) :
    ∃ t, Compiled.Cursor utfCode origin t 0xa20 ∧
      gpr t = gpr s ∧
      cond t 4 = (dword s 9 == 0) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0xa20
    (test_r32_r32_rex_effect_step 0x100000a1d 0x45 0xc9 (by decide) (by decide))
    (test_r32_r32_rex_effect_exact 0x100000a1d 0x45 0xc9 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have z : (CoreTransfer.status t).ZF = ((dword s 9 &&& dword s 9) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,z,BitVec.and_self]

theorem ata20 [DataModel σ] (h : Compiled.Cursor utfCode origin s 0xa20) :
    ∃ t, Compiled.Cursor utfCode origin t (if cond s 4 then 0xa02 else 0xa22) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := Compiled.exec h (if cond s 4 then 0xa02 else 0xa22)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000a20) (jcc_rel8_effect_step 0x100000a20 4 0xe0) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000a20) (jcc_rel8_effect_exact 0x100000a20 4 0xe0) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl
    (by change (if cond s 4 then pcAt 0xa02 else pcAt 0xa22) = _
        cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem ata22 (h : Compiled.Cursor utfCode origin s 0xa22) :
    ∃ t, Compiled.Cursor utfCode origin t 0xa25 ∧
      gpr t = gpr s ∧
      cond t 9 = !(octet s 9).msb := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0xa25
    (test_r8_r8_rex_effect_step 0x100000a22 0x45 0xc9 (by decide) (by decide))
    (test_r8_r8_rex_effect_exact 0x100000a22 0x45 0xc9 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have z : (CoreTransfer.status t).SF = (octet s 9 &&& octet s 9).msb := e.flags.2.2.2.2.1
    rw [CoreTransfer.cond,condHolds_9,z,BitVec.and_self]

theorem ata25 [DataModel σ] (h : Compiled.Cursor utfCode origin s 0xa25) :
    ∃ t, Compiled.Cursor utfCode origin t (if cond s 9 then 0xa00 else 0xa27) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := Compiled.exec h (if cond s 9 then 0xa00 else 0xa27)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000a25) (jcc_rel8_effect_step 0x100000a25 9 0xd9) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000a25) (jcc_rel8_effect_exact 0x100000a25 9 0xd9) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl
    (by change (if cond s 9 then pcAt 0xa00 else pcAt 0xa27) = _
        cases cond s 9 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem ata27 (h : Compiled.Cursor utfCode origin s 0xa27) :
    ∃ t, Compiled.Cursor utfCode origin t 0xa2b ∧
      gpr t = setReg (gpr s) 2 ((((gpr s 9 + 11).setWidth 32)).setWidth 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0xa2b
    (lea_r32_rex_effect_step 0x100000a27 0x41 (by decide) 2 (.base 9 (.d8 0xb)) (by decide) (by decide) (by decide))
    (lea_r32_rex_effect_exact 0x100000a27 0x41 (by decide) 2 (.base 9 (.d8 0xb)) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem ata2b (h : Compiled.Cursor utfCode origin s 0xa2b) :
    ∃ t, Compiled.Cursor utfCode origin t 0xa2e ∧
      gpr t = gpr s ∧
      cond t 2 = decide ((octet s 2).toNat < 0xcd) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0xa2e
    (cmp_r8_imm8_effect_step 0x100000a2b 0xfa 0xcd (by decide) (by decide) (by decide))
    (cmp_r8_imm8_effect_exact 0x100000a2b 0xfa 0xcd (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (octet s 2) 0xcd := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_2,f,Refine.cmpSpec_CF]
    rfl

theorem ata2e [DataModel σ] (h : Compiled.Cursor utfCode origin s 0xa2e) :
    ∃ t, Compiled.Cursor utfCode origin t (if cond s 2 then 0xa02 else 0xa30) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := Compiled.exec h (if cond s 2 then 0xa02 else 0xa30)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000a2e) (jcc_rel8_effect_step 0x100000a2e 2 0xd2) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000a2e) (jcc_rel8_effect_exact 0x100000a2e 2 0xd2) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl
    (by change (if cond s 2 then pcAt 0xa02 else pcAt 0xa30) = _
        cases cond s 2 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

end JobChannel.Controller
