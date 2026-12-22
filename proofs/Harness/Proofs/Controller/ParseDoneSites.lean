import Harness.Proofs.Controller.ParseCode
import X86Proofs.Instructions.Add.Generated.Imm8.Triple
import X86Proofs.Instructions.Branch.Triple
import X86Proofs.Instructions.Cmov.Generated.RR.Triple
import X86Proofs.Instructions.Cmp.Generated.RR.Triple
import X86Proofs.Instructions.Mov.Triple
import X86Proofs.Instructions.Setcc.Generated.R8.Triple
import X86Proofs.Instructions.Shl.Generated.R.Triple
import X86Proofs.Instructions.Test.Generated.R8Imm8.Triple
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

theorem at7ff (h : Compiled.Cursor parseCode origin s 0x7ff) :
    ∃ t, Compiled.Cursor parseCode origin t 0x801 ∧
      gpr t = setReg (gpr s) 0 ((dword s 0 ^^^ dword s 0).setWidth 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x801
    (xor_r32_r32_effect_step 0x1000007ff 0xc0 (by decide))
    (xor_r32_r32_effect_exact 0x1000007ff 0xc0 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem at801 (h : Compiled.Cursor parseCode origin s 0x801) :
    ∃ t, Compiled.Cursor parseCode origin t 0x803 ∧
      gpr t = gpr s ∧
      cond t 5 = !(dword s 6 == 0) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x803
    (test_r32_r32_effect_step 0x100000801 0xf6 (by decide))
    (test_r32_r32_effect_exact 0x100000801 0xf6 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have z : (CoreTransfer.status t).ZF = ((dword s 6 &&& dword s 6) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_5,z,BitVec.and_self]

theorem at803 (h : Compiled.Cursor parseCode origin s 0x803) :
    ∃ t, Compiled.Cursor parseCode origin t 0x806 ∧
      gpr t = setReg (gpr s) 0 (mergeGPR 8 (if cond s 5 then 1 else 0) (gpr s 0)) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x806
    (X86Proofs.Lift.StepEffect.atFlags fun c => (setcc_r8_effect_step 0x100000803 5 0xc0 (by decide) (by decide) c))
    (X86Proofs.Lift.StepExact.atFlags fun c => (setcc_r8_effect_exact 0x100000803 5 0xc0 (by decide) (by decide) c))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem at806 (h : Compiled.Cursor parseCode origin s 0x806) :
    ∃ t, Compiled.Cursor parseCode origin t 0x809 ∧
      gpr t = setReg (gpr s) 0 ((dword s 0 <<< 2).setWidth 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x809
    (shl_r32_imm8_effect_step 0x100000806 0xe0 0x2 (by decide) (by decide))
    (shl_r32_imm8_effect_exact 0x100000806 0xe0 0x2 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem at809 (h : Compiled.Cursor parseCode origin s 0x809) :
    ∃ t, Compiled.Cursor parseCode origin t 0x80e ∧
      gpr t = setReg (gpr s) 1 0x1 := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x80e
    (mov_r32_imm32_effect_step 0x100000809 0xb9 (by decide) 0x1)
    (mov_r32_imm32_effect_exact 0x100000809 0xb9 (by decide) 0x1)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem at80e [DataModel σ] [StackModel σ] (h : Compiled.Cursor parseCode origin s 0x80e) :
    ∃ t, Compiled.Cursor parseCode origin t 0x817 ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x817
    (jmp_rel8_effect_step_data 0x10000080e 0x7 (Nat.lt_of_lt_of_le (by decide) h.wide))
    (jmp_rel8_effect_exact_data 0x10000080e 0x7 (Nat.lt_of_lt_of_le (by decide) h.wide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem at817 (h : Compiled.Cursor parseCode origin s 0x817) :
    ∃ t, Compiled.Cursor parseCode origin t 0x819 ∧
      gpr t = gpr s ∧
      cond t 5 = !((dword s 3) == (dword s 7)) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x819
    (cmp_r32_r32_effect_step 0x100000817 0xfb (by decide))
    (cmp_r32_r32_effect_exact 0x100000817 0xfb (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 3) (dword s 7) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

theorem at819 (h : Compiled.Cursor parseCode origin s 0x819) :
    ∃ t, Compiled.Cursor parseCode origin t 0x81c ∧
      gpr t = setReg (gpr s) 0 ((if cond s 5 then dword s 1 else dword s 0).setWidth 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x81c
    (X86Proofs.Lift.StepEffect.atFlags fun c => (cmov_r32_r32_effect_step 0x100000819 5 0xc1 (by decide) c))
    (X86Proofs.Lift.StepExact.atFlags fun c => (cmov_r32_r32_effect_exact 0x100000819 5 0xc1 (by decide) c))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem at81c (h : Compiled.Cursor parseCode origin s 0x81c) :
    ∃ t, Compiled.Cursor parseCode origin t 0x820 ∧
      gpr t = gpr s ∧
      cond t 4 = ((octet s 15 &&& 1) == 0) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x820
    (test_r8_imm8_effect_step 0x10000081c 0x41 0xc7 0x1 (by decide) (by decide) (by decide))
    (test_r8_imm8_effect_exact 0x10000081c 0x41 0xc7 0x1 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have z : (CoreTransfer.status t).ZF = ((octet s 15 &&& 1) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,z]

theorem at820 (h : Compiled.Cursor parseCode origin s 0x820) :
    ∃ t, Compiled.Cursor parseCode origin t 0x823 ∧
      gpr t = setReg (gpr s) 0 ((if cond s 4 then dword s 1 else dword s 0).setWidth 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x823
    (X86Proofs.Lift.StepEffect.atFlags fun c => (cmov_r32_r32_effect_step 0x100000820 4 0xc1 (by decide) c))
    (X86Proofs.Lift.StepExact.atFlags fun c => (cmov_r32_r32_effect_exact 0x100000820 4 0xc1 (by decide) c))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem at823 (h : Compiled.Cursor parseCode origin s 0x823) :
    ∃ t, Compiled.Cursor parseCode origin t 0x827 ∧
      gpr t = setReg (gpr s) 4 (gpr s 4 + 40) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x827
    (add_r64_imm8_effect_step 0x100000823 0x48 0xc4 0x28 (by decide) (by decide) (by decide))
    (add_r64_imm8_effect_exact 0x100000823 0x48 0xc4 0x28 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 4) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 4,.flags,.rip]; simp; exact ne) rfl

end JobChannel.Controller
