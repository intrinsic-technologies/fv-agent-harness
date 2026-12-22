import Harness.Proofs.Controller.ParseCode
import X86Proofs.Instructions.Add.Generated.RR.Triple
import X86Proofs.Instructions.Branch.Triple
import X86Proofs.Instructions.Inc.Generated.R.Triple
import X86Proofs.Instructions.Lea.Triple
import X86Proofs.Instructions.Mov.Generated.R8Imm8.Triple
import X86Proofs.Instructions.Mov.Generated.RM.Triple
import X86Proofs.Instructions.MovLoad.Triple
import X86Proofs.Instructions.Test.Generated.R8.Triple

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

theorem at7d5 (h : Compiled.Cursor parseCode origin s 0x7d5) :
    ∃ t, Compiled.Cursor parseCode origin t 0x7d7 ∧
      gpr t = setReg (gpr s) 3 ((dword s 3 + dword s 6).setWidth 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x7d7
    (add_r32_r32_effect_step 0x1000007d5 0xf3 (by decide))
    (add_r32_r32_effect_exact 0x1000007d5 0xf3 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 3) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 3,.flags,.rip]; simp; exact ne) rfl

theorem at7d7 [DataModel σ] (h : Compiled.Cursor parseCode origin s 0x7d7)
    (read : DataReadable s (gpr s 5 + (-44#64)) 4) :
    ∃ t, Compiled.Cursor parseCode origin t 0x7da ∧
      gpr t = setReg (gpr s) 6 ((memLoad s.external (gpr s 5 + (-44#64)) 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x7da
    (mov_r32_m32_low_effect_step_data 0x1000007d7 6 (.base 5 (.d8 0xd4)) (by decide) (by decide) (by decide))
    (mov_r32_m32_low_effect_exact_data 0x1000007d7 6 (.base 5 (.d8 0xd4)) (by decide) (by decide) (by decide))
    ⟨h.rip,read⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem at7da (h : Compiled.Cursor parseCode origin s 0x7da) :
    ∃ t, Compiled.Cursor parseCode origin t 0x7dc ∧
      gpr t = setReg (gpr s) 6 ((dword s 6 + 1).setWidth 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x7dc
    (inc_r32_effect_step 0x1000007da 0xc6 (by decide) (by decide))
    (inc_r32_effect_exact 0x1000007da 0xc6 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.flags,.rip]; simp; exact ne) rfl

theorem at7dc (h : Compiled.Cursor parseCode origin s 0x7dc) :
    ∃ t, Compiled.Cursor parseCode origin t 0x7df ∧
      gpr t = setReg (gpr s) 8 (mergeGPR 8 1 (gpr s 8)) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x7df
    (mov_r8_imm8_rex_effect_step 0x1000007dc 0x41 (by decide) 0xb0 (by decide) 0x1)
    (mov_r8_imm8_rex_effect_exact 0x1000007dc 0x41 (by decide) 0xb0 (by decide) 0x1)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 8) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 8,.rip]; simp; exact ne) rfl

theorem at7df [DataModel σ] (h : Compiled.Cursor parseCode origin s 0x7df)
    (read : DataReadable s (gpr s 5 + (-64#64)) 8) :
    ∃ t, Compiled.Cursor parseCode origin t 0x7e3 ∧
      gpr t = setReg (gpr s) 9 (memLoad s.external (gpr s 5 + (-64#64)) 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x7e3
    (mov_r64_m64_effect_step_data 0x1000007df 0x4c (by decide) 1 (.base 5 (.d8 0xc0)) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x1000007df 0x4c (by decide) 1 (.base 5 (.d8 0xc0)) (by decide) (by decide) (by decide))
    ⟨h.rip,read⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 9) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 9,.rip]; simp; exact ne) rfl

theorem at7e3 (h : Compiled.Cursor parseCode origin s 0x7e3) :
    ∃ t, Compiled.Cursor parseCode origin t 0x7ea ∧
      gpr t = setReg (gpr s) 10 itemsAddr := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x7ea
    (lea_r64_effect_step 0x1000007e3 0x4c (by decide) 2 (.rip 0x301826) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x1000007e3 0x4c (by decide) 2 (.rip 0x301826) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 10) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 10,.rip]; simp; exact ne) rfl

theorem at7ea (h : Compiled.Cursor parseCode origin s 0x7ea) :
    ∃ t, Compiled.Cursor parseCode origin t 0x7f1 ∧
      gpr t = setReg (gpr s) 11 replyAddr := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x7f1
    (lea_r64_effect_step 0x1000007ea 0x4c (by decide) 3 (.rip 0x20181f) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x1000007ea 0x4c (by decide) 3 (.rip 0x20181f) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 11) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 11,.rip]; simp; exact ne) rfl

theorem at7f1 (h : Compiled.Cursor parseCode origin s 0x7f1) :
    ∃ t, Compiled.Cursor parseCode origin t 0x7f4 ∧
      gpr t = gpr s ∧
      cond t 4 = (octet s 8 == 0) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x7f4
    (test_r8_r8_rex_effect_step 0x1000007f1 0x45 0xc0 (by decide) (by decide))
    (test_r8_r8_rex_effect_exact 0x1000007f1 0x45 0xc0 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have z : (CoreTransfer.status t).ZF = ((octet s 8 &&& octet s 8) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,z,BitVec.and_self]

theorem at7f4 [DataModel σ] (h : Compiled.Cursor parseCode origin s 0x7f4) :
    ∃ t, Compiled.Cursor parseCode origin t (if cond s 4 then 0x524 else 0x7fa) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := Compiled.exec h (if cond s 4 then 0x524 else 0x7fa)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000007f4) (jcc_rel32_effect_step 0x1000007f4 4 0xfffffd2a) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000007f4) (jcc_rel32_effect_exact 0x1000007f4 4 0xfffffd2a) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl
    (by change (if cond s 4 then pcAt 0x524 else pcAt 0x7fa) = _
        cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem at7fa [DataModel σ] [StackModel σ] (h : Compiled.Cursor parseCode origin s 0x7fa) :
    ∃ t, Compiled.Cursor parseCode origin t 0x57a ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x57a
    (jmp_rel32_effect_step_data 0x1000007fa 0xfffffd7b (Nat.lt_of_lt_of_le (by decide) h.wide))
    (jmp_rel32_effect_exact_data 0x1000007fa 0xfffffd7b (Nat.lt_of_lt_of_le (by decide) h.wide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

end JobChannel.Controller
