import Harness.Proofs.Controller.ParseCode
import X86Proofs.Instructions.Add.Generated.RR.Triple
import X86Proofs.Instructions.Branch.Triple
import X86Proofs.Instructions.Cmp.Generated.M8Imm8.Triple
import X86Proofs.Instructions.Lea.Triple
import X86Proofs.Instructions.Mov.Generated.R8Imm8.Triple
import X86Proofs.Instructions.Mov.Triple
import X86Proofs.Instructions.MovLoad.Triple
import X86Proofs.Instructions.Neg.Generated.R.Triple
import X86Proofs.Instructions.Shl.Generated.R.Triple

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

theorem at6fe [DataModel σ] (h : Compiled.Cursor parseCode origin s 0x6fe)
    (read : DataReadable s (gpr s 5 + (-56#64)) 1) :
    ∃ t, Compiled.Cursor parseCode origin t 0x702 ∧
      gpr t = gpr s ∧
      cond t 4 = ((memLoad s.external (gpr s 5 + (-56#64)) 8) == 0x0) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x702
    (cmp_m8_imm8_effect_step_data 0x1000006fe (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide) 0x0)
    (cmp_m8_imm8_effect_exact_data 0x1000006fe (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide) 0x0)
    ⟨h.rip,read⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (memLoad s.external (gpr s 5 + (-56#64)) 8) 0x0 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF]

theorem at702 [DataModel σ] (h : Compiled.Cursor parseCode origin s 0x702) :
    ∃ t, Compiled.Cursor parseCode origin t (if cond s 4 then 0x7aa else 0x708) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := Compiled.exec h (if cond s 4 then 0x7aa else 0x708)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000702) (jcc_rel32_effect_step 0x100000702 4 0xa2) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000702) (jcc_rel32_effect_exact 0x100000702 4 0xa2) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl
    (by change (if cond s 4 then pcAt 0x7aa else pcAt 0x708) = _
        cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem at708 (h : Compiled.Cursor parseCode origin s 0x708) :
    ∃ t, Compiled.Cursor parseCode origin t 0x70b ∧
      gpr t = setReg (gpr s) 10 (gpr s 6) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x70b
    (mov_r64_r64_effect_step 0x100000708 0x49 0xf2 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100000708 0x49 0xf2 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 10) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 10,.rip]; simp; exact ne) rfl

theorem at70b (h : Compiled.Cursor parseCode origin s 0x70b) :
    ∃ t, Compiled.Cursor parseCode origin t 0x70e ∧
      gpr t = setReg (gpr s) 10 (-gpr s 10) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x70e
    (neg_r64_effect_step 0x10000070b 0x49 0xda (by decide) (by decide) (by decide))
    (neg_r64_effect_exact 0x10000070b 0x49 0xda (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 10) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 10,.flags,.rip]; simp; exact ne) rfl

theorem at70e [DataModel σ] (h : Compiled.Cursor parseCode origin s 0x70e)
    (read : DataReadable s (gpr s 5 + (-72#64)) 8) :
    ∃ t, Compiled.Cursor parseCode origin t 0x712 ∧
      gpr t = setReg (gpr s) 2 (memLoad s.external (gpr s 5 + (-72#64)) 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x712
    (mov_r64_m64_effect_step_data 0x10000070e 0x48 (by decide) 2 (.base 5 (.d8 0xb8)) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x10000070e 0x48 (by decide) 2 (.base 5 (.d8 0xb8)) (by decide) (by decide) (by decide))
    ⟨h.rip,read⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem at712 (h : Compiled.Cursor parseCode origin s 0x712) :
    ∃ t, Compiled.Cursor parseCode origin t 0x715 ∧
      gpr t = setReg (gpr s) 11 (gpr s 2) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x715
    (mov_r64_r64_effect_step 0x100000712 0x49 0xd3 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100000712 0x49 0xd3 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 11) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 11,.rip]; simp; exact ne) rfl

theorem at715 (h : Compiled.Cursor parseCode origin s 0x715) :
    ∃ t, Compiled.Cursor parseCode origin t 0x719 ∧
      gpr t = setReg (gpr s) 11 (gpr s 11 <<< 6) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x719
    (shl_r64_imm8_effect_step 0x100000715 0x49 0xe3 0x6 (by decide) (by decide) (by decide))
    (shl_r64_imm8_effect_exact 0x100000715 0x49 0xe3 0x6 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 11) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 11,.flags,.rip]; simp; exact ne) rfl

theorem at719 (h : Compiled.Cursor parseCode origin s 0x719) :
    ∃ t, Compiled.Cursor parseCode origin t 0x71c ∧
      gpr t = setReg (gpr s) 11 (gpr s 11 + gpr s 2) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x71c
    (add_r64_r64_effect_step 0x100000719 0x49 0xd3 (by decide) (by decide))
    (add_r64_r64_effect_exact 0x100000719 0x49 0xd3 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 11) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 11,.flags,.rip]; simp; exact ne) rfl

theorem at71c (h : Compiled.Cursor parseCode origin s 0x71c) :
    ∃ t, Compiled.Cursor parseCode origin t 0x71f ∧
      gpr t = setReg (gpr s) 8 (mergeGPR 8 1 (gpr s 8)) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x71f
    (mov_r8_imm8_rex_effect_step 0x10000071c 0x41 (by decide) 0xb0 (by decide) 0x1)
    (mov_r8_imm8_rex_effect_exact 0x10000071c 0x41 (by decide) 0xb0 (by decide) 0x1)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 8) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 8,.rip]; simp; exact ne) rfl

theorem at71f (h : Compiled.Cursor parseCode origin s 0x71f) :
    ∃ t, Compiled.Cursor parseCode origin t 0x725 ∧
      gpr t = setReg (gpr s) 13 0x1 := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x725
    (mov_r32_imm32_rex_effect_step 0x10000071f 0x41 0xbd (by decide) (by decide) 0x1)
    (mov_r32_imm32_rex_effect_exact 0x10000071f 0x41 0xbd (by decide) (by decide) 0x1)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 13) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 13,.rip]; simp; exact ne) rfl

theorem at725 [DataModel σ] [StackModel σ] (h : Compiled.Cursor parseCode origin s 0x725) :
    ∃ t, Compiled.Cursor parseCode origin t 0x756 ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x756
    (jmp_rel8_effect_step_data 0x100000725 0x2f (Nat.lt_of_lt_of_le (by decide) h.wide))
    (jmp_rel8_effect_exact_data 0x100000725 0x2f (Nat.lt_of_lt_of_le (by decide) h.wide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem at730 (h : Compiled.Cursor parseCode origin s 0x730) :
    ∃ t, Compiled.Cursor parseCode origin t 0x734 ∧
      gpr t = setReg (gpr s) 8 (gpr s 11 + (gpr s 13 <<< 0) + 0) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x734
    (lea_r64_effect_step 0x100000730 0x4f (by decide) 0 (.sib 11 (some 13) 0 .none) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100000730 0x4f (by decide) 0 (.sib 11 (some 13) 0 .none) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 8) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 8,.rip]; simp; exact ne) rfl

theorem at734 (h : Compiled.Cursor parseCode origin s 0x734) :
    ∃ t, Compiled.Cursor parseCode origin t 0x73b ∧
      gpr t = setReg (gpr s) 12 idsAddr := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x73b
    (lea_r64_effect_step 0x100000734 0x4c (by decide) 4 (.rip 0x305965) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100000734 0x4c (by decide) 4 (.rip 0x305965) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 12) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 12,.rip]; simp; exact ne) rfl

end JobChannel.Controller
