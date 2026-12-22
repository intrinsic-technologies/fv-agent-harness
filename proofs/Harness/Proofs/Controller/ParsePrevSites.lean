import Harness.Proofs.Controller.ParseCode
import X86Proofs.Instructions.Add.Generated.Imm8.Triple
import X86Proofs.Instructions.Branch.Triple
import X86Proofs.Instructions.Cmp.Generated.RM.Triple
import X86Proofs.Instructions.Cmp.Generated.RR.Triple
import X86Proofs.Instructions.Inc.Generated.R.Triple
import X86Proofs.Instructions.Lea.Triple
import X86Proofs.Instructions.Mov.Generated.R8Imm8.Triple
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

theorem at673 (h : Compiled.Cursor parseCode origin s 0x673) :
    ∃ t, Compiled.Cursor parseCode origin t 0x676 ∧
      gpr t = setReg (gpr s) 13 (mergeGPR 8 1 (gpr s 13)) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x676
    (mov_r8_imm8_rex_effect_step 0x100000673 0x41 (by decide) 0xb5 (by decide) 0x1)
    (mov_r8_imm8_rex_effect_exact 0x100000673 0x41 (by decide) 0xb5 (by decide) 0x1)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 13) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 13,.rip]; simp; exact ne) rfl

theorem at676 (h : Compiled.Cursor parseCode origin s 0x676) :
    ∃ t, Compiled.Cursor parseCode origin t 0x67d ∧
      gpr t = setReg (gpr s) 10 (bump idsAddr 1) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x67d
    (lea_r64_effect_step 0x100000676 0x4c (by decide) 2 (.rip 0x305a24) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100000676 0x4c (by decide) 2 (.rip 0x305a24) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 10) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 10,.rip]; simp; exact ne) rfl

theorem at67d (h : Compiled.Cursor parseCode origin s 0x67d) :
    ∃ t, Compiled.Cursor parseCode origin t 0x680 ∧
      gpr t = setReg (gpr s) 11 ((dword s 11 ^^^ dword s 11).setWidth 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x680
    (xor_r32_r32_rex_effect_step 0x10000067d 0x45 0xdb (by decide) (by decide))
    (xor_r32_r32_rex_effect_exact 0x10000067d 0x45 0xdb (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 11) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 11,.flags,.rip]; simp; exact ne) rfl

theorem at680 [DataModel σ] [StackModel σ] (h : Compiled.Cursor parseCode origin s 0x680) :
    ∃ t, Compiled.Cursor parseCode origin t 0x699 ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x699
    (jmp_rel8_effect_step_data 0x100000680 0x17 (Nat.lt_of_lt_of_le (by decide) h.wide))
    (jmp_rel8_effect_exact_data 0x100000680 0x17 (Nat.lt_of_lt_of_le (by decide) h.wide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem at684 (h : Compiled.Cursor parseCode origin s 0x684) :
    ∃ t, Compiled.Cursor parseCode origin t 0x686 ∧
      gpr t = gpr s ∧
      cond t 4 = ((dword s 2) == (dword s 6)) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x686
    (cmp_r32_r32_effect_step 0x100000684 0xf2 (by decide))
    (cmp_r32_r32_effect_exact 0x100000684 0xf2 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 2) (dword s 6) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF]

theorem at686 [DataModel σ] (h : Compiled.Cursor parseCode origin s 0x686) :
    ∃ t, Compiled.Cursor parseCode origin t (if cond s 4 then 0x6d7 else 0x688) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := Compiled.exec h (if cond s 4 then 0x6d7 else 0x688)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000686) (jcc_rel8_effect_step 0x100000686 4 0x4f) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000686) (jcc_rel8_effect_exact 0x100000686 4 0x4f) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl
    (by change (if cond s 4 then pcAt 0x6d7 else pcAt 0x688) = _
        cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem at688 (h : Compiled.Cursor parseCode origin s 0x688) :
    ∃ t, Compiled.Cursor parseCode origin t 0x68b ∧
      gpr t = setReg (gpr s) 11 (gpr s 11 + 1) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x68b
    (inc_r64_effect_step 0x100000688 0x49 0xc3 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x100000688 0x49 0xc3 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 11) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 11,.flags,.rip]; simp; exact ne) rfl

theorem at68b (h : Compiled.Cursor parseCode origin s 0x68b) :
    ∃ t, Compiled.Cursor parseCode origin t 0x68f ∧
      gpr t = setReg (gpr s) 10 (gpr s 10 + 65) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x68f
    (add_r64_imm8_effect_step 0x10000068b 0x49 0xc2 0x41 (by decide) (by decide) (by decide))
    (add_r64_imm8_effect_exact 0x10000068b 0x49 0xc2 0x41 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 10) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 10,.flags,.rip]; simp; exact ne) rfl

theorem at68f [DataModel σ] (h : Compiled.Cursor parseCode origin s 0x68f)
    (read : DataReadable s (gpr s 5 + (-72#64)) 8) :
    ∃ t, Compiled.Cursor parseCode origin t 0x693 ∧
      gpr t = gpr s ∧
      cond t 2 = decide ((gpr s 11).toNat < (memLoad s.external (gpr s 5 + (-72#64)) 64).toNat) ∧
      cond t 4 = (gpr s 11 == memLoad s.external (gpr s 5 + (-72#64)) 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x693
    (cmp_r64_m64_effect_step_data 0x10000068f 0x4c (by decide) 3 (.base 5 (.d8 0xb8)) (by decide) (by decide) (by decide))
    (cmp_r64_m64_effect_exact_data 0x10000068f 0x4c (by decide) 3 (.base 5 (.d8 0xb8)) (by decide) (by decide) (by decide))
    ⟨h.rip,read⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (gpr s 11) (memLoad s.external (gpr s 5 + (-72#64)) 64) := sameFlags e.flags
    unfold CoreTransfer.cond
    rw [condHolds_2,condHolds_4,f,Refine.cmpSpec_CF,cmpSpec_ZF]; exact ⟨rfl,rfl⟩

theorem at693 (h : Compiled.Cursor parseCode origin s 0x693) :
    ∃ t, Compiled.Cursor parseCode origin t 0x697 ∧
      gpr t = setReg (gpr s) 13 (mergeGPR 8 (if cond s 2 then 1 else 0) (gpr s 13)) ∧
      cond t 4 = cond s 4 := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x697
    (X86Proofs.Lift.StepEffect.atFlags fun c => (setcc_r8_rex_effect_step 0x100000693 2 0x41 (by decide) 0xc5 (by decide) c))
    (X86Proofs.Lift.StepExact.atFlags fun c => (setcc_r8_rex_effect_exact 0x100000693 2 0x41 (by decide) 0xc5 (by decide) c))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · refine written (t := t) (s := s) (d := 13) e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 13,.rip]; simp; exact ne) rfl
  · have f : CoreTransfer.status t = CoreTransfer.status s :=
      e.agrees.agree .flags (by change _ ∉ [Component.reg 13,.rip]; decide) rfl
    rw [CoreTransfer.cond,CoreTransfer.cond,f]

theorem at697 [DataModel σ] (h : Compiled.Cursor parseCode origin s 0x697) :
    ∃ t, Compiled.Cursor parseCode origin t (if cond s 4 then 0x6fe else 0x699) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := Compiled.exec h (if cond s 4 then 0x6fe else 0x699)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000697) (jcc_rel8_effect_step 0x100000697 4 0x65) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000697) (jcc_rel8_effect_exact 0x100000697 4 0x65) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl
    (by change (if cond s 4 then pcAt 0x6fe else pcAt 0x699) = _
        cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

end JobChannel.Controller
