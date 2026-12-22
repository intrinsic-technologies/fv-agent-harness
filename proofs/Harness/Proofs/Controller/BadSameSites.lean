import Harness.Proofs.Controller.ParseCode
import X86Proofs.Instructions.Branch.Triple
import X86Proofs.Instructions.Lea.Triple
import X86Proofs.Instructions.Mov.Generated.RM.Triple
import X86Proofs.Instructions.Mov.Triple
import X86Proofs.Instructions.MovLoad.Triple
import X86Proofs.Instructions.Test.Generated.R8Imm8.Triple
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

theorem at6d3 (h : Compiled.Cursor parseCode origin s 0x6d3) :
    ∃ t, Compiled.Cursor parseCode origin t 0x6d5 ∧
      gpr t = setReg (gpr s) 2 ((dword s 6).setWidth 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x6d5
    (mov_r32_r32_effect_step 0x1000006d3 0xf2 (by decide))
    (mov_r32_r32_effect_exact 0x1000006d3 0xf2 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem at6d5 [DataModel σ] [StackModel σ] (h : Compiled.Cursor parseCode origin s 0x6d5) :
    ∃ t, Compiled.Cursor parseCode origin t 0x684 ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x684
    (jmp_rel8_effect_step_data 0x1000006d5 0xad (Nat.lt_of_lt_of_le (by decide) h.wide))
    (jmp_rel8_effect_exact_data 0x1000006d5 0xad (Nat.lt_of_lt_of_le (by decide) h.wide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem at6d7 (h : Compiled.Cursor parseCode origin s 0x6d7) :
    ∃ t, Compiled.Cursor parseCode origin t 0x6db ∧
      gpr t = gpr s ∧
      cond t 4 = ((octet s 13 &&& 1) == 0) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x6db
    (test_r8_imm8_effect_step 0x1000006d7 0x41 0xc5 0x1 (by decide) (by decide) (by decide))
    (test_r8_imm8_effect_exact 0x1000006d7 0x41 0xc5 0x1 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have z : (CoreTransfer.status t).ZF = ((octet s 13 &&& 1) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,z]

theorem at6db [DataModel σ] (h : Compiled.Cursor parseCode origin s 0x6db) :
    ∃ t, Compiled.Cursor parseCode origin t (if cond s 4 then 0x6fe else 0x6dd) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := Compiled.exec h (if cond s 4 then 0x6fe else 0x6dd)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000006db) (jcc_rel8_effect_step 0x1000006db 4 0x21) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000006db) (jcc_rel8_effect_exact 0x1000006db 4 0x21) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl
    (by change (if cond s 4 then pcAt 0x6fe else pcAt 0x6dd) = _
        cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem at6dd (h : Compiled.Cursor parseCode origin s 0x6dd) :
    ∃ t, Compiled.Cursor parseCode origin t 0x6e0 ∧
      gpr t = setReg (gpr s) 8 ((dword s 8 ^^^ dword s 8).setWidth 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x6e0
    (xor_r32_r32_rex_effect_step 0x1000006dd 0x45 0xc0 (by decide) (by decide))
    (xor_r32_r32_rex_effect_exact 0x1000006dd 0x45 0xc0 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 8) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 8,.flags,.rip]; simp; exact ne) rfl

theorem at6e0 [DataModel σ] (h : Compiled.Cursor parseCode origin s 0x6e0)
    (read : DataReadable s (gpr s 5 + (-64#64)) 8) :
    ∃ t, Compiled.Cursor parseCode origin t 0x6e4 ∧
      gpr t = setReg (gpr s) 9 (memLoad s.external (gpr s 5 + (-64#64)) 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x6e4
    (mov_r64_m64_effect_step_data 0x1000006e0 0x4c (by decide) 1 (.base 5 (.d8 0xc0)) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x1000006e0 0x4c (by decide) 1 (.base 5 (.d8 0xc0)) (by decide) (by decide) (by decide))
    ⟨h.rip,read⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 9) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 9,.rip]; simp; exact ne) rfl

theorem at6e4 (h : Compiled.Cursor parseCode origin s 0x6e4) :
    ∃ t, Compiled.Cursor parseCode origin t 0x6eb ∧
      gpr t = setReg (gpr s) 10 0x100302010 := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x6eb
    (lea_r64_effect_step 0x1000006e4 0x4c (by decide) 2 (.rip 0x301925) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x1000006e4 0x4c (by decide) 2 (.rip 0x301925) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 10) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 10,.rip]; simp; exact ne) rfl

theorem at6eb (h : Compiled.Cursor parseCode origin s 0x6eb) :
    ∃ t, Compiled.Cursor parseCode origin t 0x6f2 ∧
      gpr t = setReg (gpr s) 11 0x100202010 := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x6f2
    (lea_r64_effect_step 0x1000006eb 0x4c (by decide) 3 (.rip 0x20191e) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x1000006eb 0x4c (by decide) 3 (.rip 0x20191e) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 11) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 11,.rip]; simp; exact ne) rfl

theorem at6f2 [DataModel σ] (h : Compiled.Cursor parseCode origin s 0x6f2)
    (read : DataReadable s (gpr s 5 + (-44#64)) 4) :
    ∃ t, Compiled.Cursor parseCode origin t 0x6f5 ∧
      gpr t = setReg (gpr s) 6 ((memLoad s.external (gpr s 5 + (-44#64)) 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x6f5
    (mov_r32_m32_low_effect_step_data 0x1000006f2 6 (.base 5 (.d8 0xd4)) (by decide) (by decide) (by decide))
    (mov_r32_m32_low_effect_exact_data 0x1000006f2 6 (.base 5 (.d8 0xd4)) (by decide) (by decide) (by decide))
    ⟨h.rip,read⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem at6f5 [DataModel σ] (h : Compiled.Cursor parseCode origin s 0x6f5)
    (read : DataReadable s (gpr s 5 + (-48#64)) 4) :
    ∃ t, Compiled.Cursor parseCode origin t 0x6f9 ∧
      gpr t = setReg (gpr s) 12 ((memLoad s.external (gpr s 5 + (-48#64)) 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x6f9
    (mov_r32_m32_effect_step_data 0x1000006f5 0x44 (by decide) 4 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))
    (mov_r32_m32_effect_exact_data 0x1000006f5 0x44 (by decide) 4 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))
    ⟨h.rip,read⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 12) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 12,.rip]; simp; exact ne) rfl

theorem at6f9 [DataModel σ] [StackModel σ] (h : Compiled.Cursor parseCode origin s 0x6f9) :
    ∃ t, Compiled.Cursor parseCode origin t 0x7f1 ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x7f1
    (jmp_rel32_effect_step_data 0x1000006f9 0xf3 (Nat.lt_of_lt_of_le (by decide) h.wide))
    (jmp_rel32_effect_exact_data 0x1000006f9 0xf3 (Nat.lt_of_lt_of_le (by decide) h.wide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

end JobChannel.Controller
