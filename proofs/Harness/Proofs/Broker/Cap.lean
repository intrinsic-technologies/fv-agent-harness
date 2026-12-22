import Harness.Proofs.Broker.Code
import X86Proofs.Instructions.And.Generated.Imm8.Triple
import X86Proofs.Instructions.Branch.Triple
import X86Proofs.Instructions.Cmp.Generated.AccImm8.Triple
import X86Proofs.Instructions.Cmp.Generated.Imm8.Triple
import X86Proofs.Instructions.Lea.Generated.RM.Triple
import X86Proofs.Instructions.Mov.Triple
import X86Proofs.Instructions.Movzx.Generated.RM8.Triple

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

theorem at37 (h : Cursor entryCode origin s 0x37) :
    ∃ t, Cursor entryCode origin t 0x3c ∧
      gpr t = setReg (gpr s) 3 0x1 := by
  obtain ⟨t,go,e⟩ := exec h 0x3c
    (mov_r32_imm32_effect_step 0x100000037 0xbb (by decide) 0x1)
    (mov_r32_imm32_effect_exact 0x100000037 0xbb (by decide) 0x1)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 3) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 3,.rip]; simp; exact ne) rfl

theorem at3c (h : Cursor entryCode origin s 0x3c) :
    ∃ t, Cursor entryCode origin t 0x3f ∧
      gpr t = gpr s ∧
      cond t 5 = !((dword s 0) == 0x1) := by
  obtain ⟨t,go,e⟩ := exec h 0x3f
    (cmp_r32_imm8_effect_step 0x10000003c 0xf8 0x1 (by decide) (by decide))
    (cmp_r32_imm8_effect_exact 0x10000003c 0xf8 0x1 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 0) 0x1 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

theorem at3f [DataModel σ] (h : Cursor entryCode origin s 0x3f) :
    ∃ t, Cursor entryCode origin t (if cond s 5 then 0x54 else 0x41) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := exec h (if cond s 5 then 0x54 else 0x41)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000003f) (jcc_rel8_effect_step 0x10000003f 5 0x13) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000003f) (jcc_rel8_effect_exact 0x10000003f 5 0x13) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl
    (by change (if cond s 5 then pcAt 0x54 else pcAt 0x41) = _
        cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem at41 [DataModel σ] (h : Cursor entryCode origin s 0x41)
    (read : DataReadable s 0x100003040 1) :
    ∃ t, Cursor entryCode origin t 0x48 ∧
      gpr t = setReg (gpr s) 6 ((memLoad s.external 0x100003040 8).setWidth 64) := by
  obtain ⟨t,go,e⟩ := exec h 0x48
    (movzx_r32_m8_effect_step_data 0x100000041 6 (.rip 0x2ff8) (by decide) (by decide) (by decide))
    (movzx_r32_m8_effect_exact_data 0x100000041 6 (.rip 0x2ff8) (by decide) (by decide) (by decide))
    ⟨h.rip,read⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem at48 (h : Cursor entryCode origin s 0x48) :
    ∃ t, Cursor entryCode origin t 0x4a ∧
      gpr t = setReg (gpr s) 7 ((dword s 6).setWidth 64) := by
  obtain ⟨t,go,e⟩ := exec h 0x4a
    (mov_r32_r32_effect_step 0x100000048 0xf7 (by decide))
    (mov_r32_r32_effect_exact 0x100000048 0xf7 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem at4a (h : Cursor entryCode origin s 0x4a) :
    ∃ t, Cursor entryCode origin t 0x4d ∧
      gpr t = setReg (gpr s) 7 ((dword s 7 &&& 0x7f).setWidth 64) := by
  obtain ⟨t,go,e⟩ := exec h 0x4d
    (and_r32_imm8_effect_step 0x10000004a 0xe7 0x7f (by decide) (by decide))
    (and_r32_imm8_effect_exact 0x10000004a 0xe7 0x7f (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.flags,.rip]; simp; exact ne) rfl

theorem at4d (h : Cursor entryCode origin s 0x4d) :
    ∃ t, Cursor entryCode origin t 0x50 ∧
      gpr t = setReg (gpr s) 0 ((((gpr s 7 + -17#64).setWidth 32)).setWidth 64) := by
  obtain ⟨t,go,e⟩ := exec h 0x50
    (lea_r32_effect_step 0x10000004d 0 (.base 7 (.d8 0xef)) (by decide) (by decide) (by decide))
    (lea_r32_effect_exact 0x10000004d 0 (.base 7 (.d8 0xef)) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem at50 (h : Cursor entryCode origin s 0x50) :
    ∃ t, Cursor entryCode origin t 0x52 ∧
      gpr t = gpr s ∧
      cond t 3 = !decide ((octet s 0).toNat < 0xf0) := by
  obtain ⟨t,go,e⟩ := exec h 0x52
    (cmp_al_imm8_effect_step 0x100000050 0xf0)
    (cmp_al_imm8_effect_exact 0x100000050 0xf0)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (octet s 0) 0xf0 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_3,f,Refine.cmpSpec_CF]
    rfl

theorem at52 [DataModel σ] (h : Cursor entryCode origin s 0x52) :
    ∃ t, Cursor entryCode origin t (if cond s 3 then 0x7a else 0x54) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := exec h (if cond s 3 then 0x7a else 0x54)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000052) (jcc_rel8_effect_step 0x100000052 3 0x26) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000052) (jcc_rel8_effect_exact 0x100000052 3 0x26) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl
    (by change (if cond s 3 then pcAt 0x7a else pcAt 0x54) = _
        cases cond s 3 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

end Binary

end JobChannel.Broker.Linked
