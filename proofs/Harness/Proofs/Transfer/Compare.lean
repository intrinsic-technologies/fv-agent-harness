import Harness.Proofs.Transfer.Code
import X86Proofs.Instructions.Cmp.Generated.R8Imm8.Triple
import X86Proofs.Instructions.Cmp.Generated.RR.Triple
import X86Proofs.Instructions.Setcc.Generated.R8.Triple
import X86Proofs.Instructions.Or.Generated.R8.Triple

set_option autoImplicit false
namespace JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate _root_.JobChannel.Harness
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u : X86.State σ}

omit [Bindings] in
private theorem all_flags {f g : StatusFlags} (h : (StatusFlagsOutcome.ofStatusFlags f).Allows g) :
    g = f := by
  cases f; cases g
  exact StatusFlags.mk.injEq .. |>.mpr h

omit [Bindings] in
private theorem nonpositive (n : Word) :
    ((n == 0) || (n.msb != false)) = decide (n.toInt ≤ 0) := by
  rw [Bool.eq_iff_iff]
  simp only [BitVec.msb_eq_toInt,Bool.or_eq_true,beq_iff_eq,← BitVec.toInt_inj,
    show (0 : Word).toInt = (0 : Int) by rfl,bne_iff_ne,Bool.not_eq_false,decide_eq_true_eq]
  omega

theorem positiveTest (h : Here s 0x24) :
    ∃ t, Same s t 0x27 ∧ cond t 14 = decide ((gpr s 0).toInt ≤ 0) := by
  obtain ⟨t,go,e⟩ := one h 0x27
    (test_r64_r64_effect_step 0x100000b24 0x48 0xc0 (by decide) (by decide))
    (test_r64_r64_effect_exact 0x100000b24 0x48 0xc0 (by decide) (by decide)) rfl rfl rfl
  refine ⟨t,⟨go,fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl⟩,?_⟩
  have z : (status t).ZF = ((gpr s 0 &&& gpr s 0) == 0) := e.flags.2.2.2.1
  have sign : (status t).SF = (gpr s 0 &&& gpr s 0).msb := e.flags.2.2.2.2.1
  have ov : (status t).OF = false := e.flags.2.2.2.2.2
  rw [cond,condHolds_14,z,sign,ov,BitVec.and_self]
  exact nonpositive _

theorem storeNonpositive (h : Here s 0x27) :
    ∃ t, Edit s t 0x2a 1 (mergeGPR 8 (if cond s 14 then 1 else 0) (gpr s 1)) := by
  obtain ⟨t,go,e⟩ := one h 0x2a
    (X86Proofs.Lift.StepEffect.atFlags fun c => (setcc_r8_effect_step 0x100000b27 14 0xc1 (by decide) (by decide) c))
    (X86Proofs.Lift.StepExact.atFlags fun c => (setcc_r8_effect_exact 0x100000b27 14 0xc1 (by decide) (by decide) c)) rfl rfl rfl
  refine ⟨t,go,e.writes,?_⟩
  exact fun j ne => e.agrees.agree (.reg j)
    (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem limitTest (h : Here s 0x2a) :
    ∃ t, Same s t 0x2d ∧ cond t 15 = !decide ((gpr s 0).toInt ≤ (gpr s 2).toInt) := by
  obtain ⟨t,go,e⟩ := one h 0x2d
    (cmp_r64_r64_effect_step 0x100000b2a 0x48 0xd0 (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x100000b2a 0x48 0xd0 (by decide) (by decide)) rfl rfl rfl
  refine ⟨t,⟨go,fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl⟩,?_⟩
  have flags : status t = cmpSpec (gpr s 0) (gpr s 2) := all_flags e.flags
  rw [cond,condHolds_15,flags,cmpSpec_ZF,Refine.cmpSpec_lt,Refine.beq_or_toInt_lt]

theorem storeExcess (h : Here s 0x2d) :
    ∃ t, Edit s t 0x30 2 (mergeGPR 8 (if cond s 15 then 1 else 0) (gpr s 2)) := by
  obtain ⟨t,go,e⟩ := one h 0x30
    (X86Proofs.Lift.StepEffect.atFlags fun c => (setcc_r8_effect_step 0x100000b2d 15 0xc2 (by decide) (by decide) c))
    (X86Proofs.Lift.StepExact.atFlags fun c => (setcc_r8_effect_exact 0x100000b2d 15 0xc2 (by decide) (by decide) c)) rfl rfl rfl
  refine ⟨t,go,e.writes,?_⟩
  exact fun j ne => e.agrees.agree (.reg j)
    (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem combine (h : Here s 0x30) :
    ∃ t, Edit s t 0x32 2 (mergeGPR 8 (octet s 2 ||| octet s 1) (gpr s 2)) ∧
      (status t).ZF = ((octet s 2 ||| octet s 1) == 0) := by
  obtain ⟨t,go,e⟩ := one h 0x32
    (or_r8_r8_effect_step 0x100000b30 0xca (by decide) (by decide) (by decide))
    (or_r8_r8_effect_exact 0x100000b30 0xca (by decide) (by decide) (by decide)) rfl rfl rfl
  refine ⟨t,⟨go,e.writes,?_⟩,e.flags.2.2.2.1⟩
  exact fun j ne => e.agrees.agree (.reg j)
    (by change _ ∉ [Component.reg 2,.flags,.rip]; simp; exact ne) rfl

theorem testError (h : Here s 0x48) :
    ∃ t, Same s t 0x4b ∧ cond t 4 = (octet s 2 == 1) := by
  obtain ⟨t,go,e⟩ := one h 0x4b
    (cmp_r8_imm8_effect_step 0x100000b48 0xfa 0x1 (by decide) (by decide) (by decide))
    (cmp_r8_imm8_effect_exact 0x100000b48 0xfa 0x1 (by decide) (by decide) (by decide)) rfl rfl rfl
  refine ⟨t,⟨go,fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl⟩,?_⟩
  have flags : status t = cmpSpec (octet s 2) 1 := all_flags e.flags
  rw [cond,condHolds_4,flags,cmpSpec_ZF]

theorem testEmpty (h : Here s 0x4d) :
    ∃ t, Same s t 0x50 ∧ cond t 4 = (dword s 8 == 0) := by
  obtain ⟨t,go,e⟩ := one h 0x50
    (test_r32_r32_rex_effect_step 0x100000b4d 0x45 0xc0 (by decide) (by decide))
    (test_r32_r32_rex_effect_exact 0x100000b4d 0x45 0xc0 (by decide) (by decide)) rfl rfl rfl
  refine ⟨t,⟨go,fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl⟩,?_⟩
  have z : (status t).ZF = ((dword s 8 &&& dword s 8) == 0) := e.flags.2.2.2.1
  rw [cond,condHolds_4,z,BitVec.and_self]

theorem testChunk (h : Here s 0x52) :
    ∃ t, Same s t 0x59 ∧ (status t).CF = decide ((dword s 8).toNat < 4096) := by
  obtain ⟨t,go,e⟩ := one h 0x59
    (cmp_r32_imm32_rex_effect_step 0x100000b52 0x41 0xf8 0x1000 (by decide) (by decide) (by decide))
    (cmp_r32_imm32_rex_effect_exact 0x100000b52 0x41 0xf8 0x1000 (by decide) (by decide) (by decide)) rfl rfl rfl
  refine ⟨t,⟨go,fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl⟩,?_⟩
  have flags : status t = cmpSpec (dword s 8) 4096 := all_flags e.flags
  rw [flags,Refine.cmpSpec_CF]
  rfl

theorem testRead (h : Here s 0x62) :
    ∃ t, Same s t 0x66 ∧ cond t 5 = !(dword s 9 == 1) := by
  obtain ⟨t,go,e⟩ := one h 0x66
    (cmp_r32_imm8_rex_effect_step 0x100000b62 0x41 0xf9 0x1 (by decide) (by decide) (by decide))
    (cmp_r32_imm8_rex_effect_exact 0x100000b62 0x41 0xf9 0x1 (by decide) (by decide) (by decide)) rfl rfl rfl
  refine ⟨t,⟨go,fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl⟩,?_⟩
  have flags : status t = cmpSpec (dword s 9) 1 := all_flags e.flags
  rw [cond,condHolds_5,flags,cmpSpec_ZF]

end JobChannel.CoreTransfer
