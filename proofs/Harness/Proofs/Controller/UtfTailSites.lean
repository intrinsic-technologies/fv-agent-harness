import Harness.Proofs.Controller.UtfCode
import X86Proofs.Instructions.And.Generated.R8Imm8.Triple
import X86Proofs.Instructions.Branch.Triple
import X86Proofs.Instructions.Cmp.Generated.R8Imm8.Triple
import X86Proofs.Instructions.Dec.Generated.R.Triple
import X86Proofs.Instructions.Inc.Generated.R.Triple
import X86Proofs.Instructions.Mov.Triple
import X86Proofs.Instructions.Movzx.Generated.RM8.Triple
import X86Proofs.Instructions.NopMem.Triple
import X86Proofs.Instructions.Setcc.Generated.R8.Triple
import X86Proofs.Instructions.Sub.Generated.Imm8.Triple
import X86Proofs.Instructions.Test.Generated.R8.Triple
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

theorem ataa3 (h : Compiled.Cursor utfCode origin s 0xaa3) :
    ∃ t, Compiled.Cursor utfCode origin t 0xaa5 ∧
      gpr t = setReg (gpr s) 2 ((dword s 2 - 1).setWidth 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0xaa5
    (dec_r32_effect_step 0x100000aa3 0xca (by decide) (by decide))
    (dec_r32_effect_exact 0x100000aa3 0xca (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.flags,.rip]; simp; exact ne) rfl

theorem ataa5 (h : Compiled.Cursor utfCode origin s 0xaa5) :
    ∃ t, Compiled.Cursor utfCode origin t 0xab0 ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0xab0
    (nop_m_effect_step 0x100000aa5 [0x66, 0x66, 0x2E] (by decide) (by decide) (.sib 0 (some 0) 0 (.d32 0x0)) (by decide) (by decide) (by decide))
    (nop_m_effect_exact 0x100000aa5 [0x66, 0x66, 0x2E] (by decide) (by decide) (.sib 0 (some 0) 0 (.d32 0x0)) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem atab0 [DataModel σ] (h : Compiled.Cursor utfCode origin s 0xab0)
    (read : DataReadable s (gpr s 7 + 0) 1) :
    ∃ t, Compiled.Cursor utfCode origin t 0xab3 ∧
      gpr t = setReg (gpr s) 1 ((memLoad s.external (gpr s 7 + 0) 8).setWidth 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0xab3
    (movzx_r32_m8_effect_step_data 0x100000ab0 1 (.base 7 .none) (by decide) (by decide) (by decide))
    (movzx_r32_m8_effect_exact_data 0x100000ab0 1 (.base 7 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,read⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem atab3 (h : Compiled.Cursor utfCode origin s 0xab3) :
    ∃ t, Compiled.Cursor utfCode origin t 0xab6 ∧
      gpr t = setReg (gpr s) 7 (gpr s 7 + 1) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0xab6
    (inc_r64_effect_step 0x100000ab3 0x48 0xc7 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x100000ab3 0x48 0xc7 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.flags,.rip]; simp; exact ne) rfl

theorem atab6 (h : Compiled.Cursor utfCode origin s 0xab6) :
    ∃ t, Compiled.Cursor utfCode origin t 0xab9 ∧
      gpr t = setReg (gpr s) 1 (mergeGPR 8 (octet s 1 &&& 0xc0) (gpr s 1)) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0xab9
    (and_r8_imm8_effect_step 0x100000ab6 0xe1 0xc0 (by decide) (by decide) (by decide))
    (and_r8_imm8_effect_exact 0x100000ab6 0xe1 0xc0 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl

theorem atab9 (h : Compiled.Cursor utfCode origin s 0xab9) :
    ∃ t, Compiled.Cursor utfCode origin t 0xabc ∧
      gpr t = setReg (gpr s) 2 ((dword s 2 - 1).setWidth 64) ∧
      cond t 2 = decide ((dword s 2).toNat < 1) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0xabc
    (sub_r32_imm8_effect_step 0x100000ab9 0xea 0x1 (by decide) (by decide))
    (sub_r32_imm8_effect_exact 0x100000ab9 0xea 0x1 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · refine written (t := t) (s := s) (d := 2) e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.flags,.rip]; simp; exact ne) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 2) 1 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_2,f,Refine.cmpSpec_CF]
    rfl

theorem atabc (h : Compiled.Cursor utfCode origin s 0xabc) :
    ∃ t, Compiled.Cursor utfCode origin t 0xac0 ∧
      gpr t = setReg (gpr s) 6 (mergeGPR 8 (if cond s 2 then 1 else 0) (gpr s 6)) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0xac0
    (X86Proofs.Lift.StepEffect.atFlags fun c => (setcc_r8_rex_effect_step 0x100000abc 2 0x40 (by decide) 0xc6 (by decide) c))
    (X86Proofs.Lift.StepExact.atFlags fun c => (setcc_r8_rex_effect_exact 0x100000abc 2 0x40 (by decide) 0xc6 (by decide) c))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem atac0 (h : Compiled.Cursor utfCode origin s 0xac0) :
    ∃ t, Compiled.Cursor utfCode origin t 0xac3 ∧
      gpr t = gpr s ∧
      cond t 5 = !((octet s 1) == 0x80) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0xac3
    (cmp_r8_imm8_effect_step 0x100000ac0 0xf9 0x80 (by decide) (by decide) (by decide))
    (cmp_r8_imm8_effect_exact 0x100000ac0 0xf9 0x80 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (octet s 1) 0x80 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

theorem atac3 (h : Compiled.Cursor utfCode origin s 0xac3) :
    ∃ t, Compiled.Cursor utfCode origin t 0xac6 ∧
      gpr t = setReg (gpr s) 1 (mergeGPR 8 (if cond s 5 then 1 else 0) (gpr s 1)) ∧
      cond t 5 = cond s 5 := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0xac6
    (X86Proofs.Lift.StepEffect.atFlags fun c => (setcc_r8_effect_step 0x100000ac3 5 0xc1 (by decide) (by decide) c))
    (X86Proofs.Lift.StepExact.atFlags fun c => (setcc_r8_effect_exact 0x100000ac3 5 0xc1 (by decide) (by decide) c))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · refine written (t := t) (s := s) (d := 1) e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl
  · have f : CoreTransfer.status t = CoreTransfer.status s :=
      e.agrees.agree .flags (by change _ ∉ [Component.reg 1,.rip]; decide) rfl
    rw [CoreTransfer.cond,CoreTransfer.cond,f]

theorem atac6 [DataModel σ] (h : Compiled.Cursor utfCode origin s 0xac6) :
    ∃ t, Compiled.Cursor utfCode origin t (if cond s 5 then 0xacd else 0xac8) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := Compiled.exec h (if cond s 5 then 0xacd else 0xac8)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000ac6) (jcc_rel8_effect_step 0x100000ac6 5 0x5) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000ac6) (jcc_rel8_effect_exact 0x100000ac6 5 0x5) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl
    (by change (if cond s 5 then pcAt 0xacd else pcAt 0xac8) = _
        cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem atac8 (h : Compiled.Cursor utfCode origin s 0xac8) :
    ∃ t, Compiled.Cursor utfCode origin t 0xacb ∧
      gpr t = gpr s ∧
      cond t 4 = (octet s 6 == 0) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0xacb
    (test_r8_r8_rex_effect_step 0x100000ac8 0x40 0xf6 (by decide) (by decide))
    (test_r8_r8_rex_effect_exact 0x100000ac8 0x40 0xf6 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have z : (CoreTransfer.status t).ZF = ((octet s 6 &&& octet s 6) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,z,BitVec.and_self]

theorem atacb [DataModel σ] (h : Compiled.Cursor utfCode origin s 0xacb) :
    ∃ t, Compiled.Cursor utfCode origin t (if cond s 4 then 0xab0 else 0xacd) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := Compiled.exec h (if cond s 4 then 0xab0 else 0xacd)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000acb) (jcc_rel8_effect_step 0x100000acb 4 0xe3) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000acb) (jcc_rel8_effect_exact 0x100000acb 4 0xe3) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl
    (by change (if cond s 4 then pcAt 0xab0 else pcAt 0xacd) = _
        cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem atacd (h : Compiled.Cursor utfCode origin s 0xacd) :
    ∃ t, Compiled.Cursor utfCode origin t 0xad0 ∧
      gpr t = setReg (gpr s) 6 ((dword s 8).setWidth 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0xad0
    (mov_r32_r32_rex_effect_step 0x100000acd 0x44 0xc6 (by decide) (by decide))
    (mov_r32_r32_rex_effect_exact 0x100000acd 0x44 0xc6 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem atad0 [DataModel σ] [StackModel σ] (h : Compiled.Cursor utfCode origin s 0xad0) :
    ∃ t, Compiled.Cursor utfCode origin t 0xa02 ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0xa02
    (jmp_rel32_effect_step_data 0x100000ad0 0xffffff2d (Nat.lt_of_lt_of_le (by decide) h.wide))
    (jmp_rel32_effect_exact_data 0x100000ad0 0xffffff2d (Nat.lt_of_lt_of_le (by decide) h.wide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem ataf6 (h : Compiled.Cursor utfCode origin s 0xaf6) :
    ∃ t, Compiled.Cursor utfCode origin t 0xaf8 ∧
      gpr t = setReg (gpr s) 0 ((dword s 0 ^^^ dword s 0).setWidth 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0xaf8
    (xor_r32_r32_effect_step 0x100000af6 0xc0 (by decide))
    (xor_r32_r32_effect_exact 0x100000af6 0xc0 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

end JobChannel.Controller
