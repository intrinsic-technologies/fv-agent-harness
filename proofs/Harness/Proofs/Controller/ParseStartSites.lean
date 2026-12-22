import Harness.Proofs.Controller.ParseCode
import X86Proofs.Instructions.Branch.Triple
import X86Proofs.Instructions.Cmp.Generated.R8Imm8.Triple
import X86Proofs.Instructions.Lea.Generated.RM.Triple
import X86Proofs.Instructions.Mov.Triple
import X86Proofs.Instructions.Movzx.Generated.RM8.Triple
import X86Proofs.Instructions.Setcc.Generated.R8.Triple
import X86Proofs.Instructions.Sub.Generated.Imm8.Triple
import X86Proofs.Instructions.Test.Generated.RR.Triple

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

theorem at4c0 [DataModel σ] (h : Compiled.Cursor parseCode origin s 0x4c0)
    (read : DataReadable s (replyAddr) 1) :
    ∃ t, Compiled.Cursor parseCode origin t 0x4c8 ∧
      gpr t = setReg (gpr s) 9 ((memLoad s.external (replyAddr) 8).setWidth 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x4c8
    (movzx_r32_m8_rex_effect_step_data 0x1000004c0 0x44 (by decide) 1 (.rip 0x201b48) (by decide) (by decide) (by decide))
    (movzx_r32_m8_rex_effect_exact_data 0x1000004c0 0x44 (by decide) 1 (.rip 0x201b48) (by decide) (by decide) (by decide))
    ⟨h.rip,read⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 9) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 9,.rip]; simp; exact ne) rfl

theorem at4c8 (h : Compiled.Cursor parseCode origin s 0x4c8) :
    ∃ t, Compiled.Cursor parseCode origin t 0x4cc ∧
      gpr t = setReg (gpr s) 1 ((((gpr s 9 + -9#64).setWidth 32)).setWidth 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x4cc
    (lea_r32_rex_effect_step 0x1000004c8 0x41 (by decide) 1 (.base 9 (.d8 0xf7)) (by decide) (by decide) (by decide))
    (lea_r32_rex_effect_exact 0x1000004c8 0x41 (by decide) 1 (.base 9 (.d8 0xf7)) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem at4cc (h : Compiled.Cursor parseCode origin s 0x4cc) :
    ∃ t, Compiled.Cursor parseCode origin t 0x4d1 ∧
      gpr t = setReg (gpr s) 0 0x1 := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x4d1
    (mov_r32_imm32_effect_step 0x1000004cc 0xb8 (by decide) 0x1)
    (mov_r32_imm32_effect_exact 0x1000004cc 0xb8 (by decide) 0x1)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem at4d1 (h : Compiled.Cursor parseCode origin s 0x4d1) :
    ∃ t, Compiled.Cursor parseCode origin t 0x4d4 ∧
      gpr t = gpr s ∧
      cond t 2 = decide ((octet s 1).toNat < 0xf8) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x4d4
    (cmp_r8_imm8_effect_step 0x1000004d1 0xf9 0xf8 (by decide) (by decide) (by decide))
    (cmp_r8_imm8_effect_exact 0x1000004d1 0xf9 0xf8 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (octet s 1) 0xf8 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_2,f,Refine.cmpSpec_CF]
    rfl

theorem at4d4 [DataModel σ] (h : Compiled.Cursor parseCode origin s 0x4d4) :
    ∃ t, Compiled.Cursor parseCode origin t (if cond s 2 then 0x831 else 0x4da) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := Compiled.exec h (if cond s 2 then 0x831 else 0x4da)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000004d4) (jcc_rel32_effect_step 0x1000004d4 2 0x357) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000004d4) (jcc_rel32_effect_exact 0x1000004d4 2 0x357) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl
    (by change (if cond s 2 then pcAt 0x831 else pcAt 0x4da) = _
        cases cond s 2 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem at4db (h : Compiled.Cursor parseCode origin s 0x4db) :
    ∃ t, Compiled.Cursor parseCode origin t 0x4de ∧
      gpr t = setReg (gpr s) 5 (gpr s 4) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x4de
    (mov_r64_r64_effect_step 0x1000004db 0x48 0xe5 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x1000004db 0x48 0xe5 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 5) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 5,.rip]; simp; exact ne) rfl

theorem at4e7 (h : Compiled.Cursor parseCode origin s 0x4e7) :
    ∃ t, Compiled.Cursor parseCode origin t 0x4eb ∧
      gpr t = setReg (gpr s) 4 (gpr s 4 - 40) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x4eb
    (sub_r64_imm8_effect_step 0x1000004e7 0x48 0xec 0x28 (by decide) (by decide) (by decide))
    (sub_r64_imm8_effect_exact 0x1000004e7 0x48 0xec 0x28 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 4) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 4,.flags,.rip]; simp; exact ne) rfl

theorem at4eb (h : Compiled.Cursor parseCode origin s 0x4eb) :
    ∃ t, Compiled.Cursor parseCode origin t 0x4f0 ∧
      gpr t = setReg (gpr s) 1 0x1 := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x4f0
    (mov_r32_imm32_effect_step 0x1000004eb 0xb9 (by decide) 0x1)
    (mov_r32_imm32_effect_exact 0x1000004eb 0xb9 (by decide) 0x1)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem at4f0 (h : Compiled.Cursor parseCode origin s 0x4f0) :
    ∃ t, Compiled.Cursor parseCode origin t 0x4f3 ∧
      gpr t = gpr s ∧
      cond t 4 = (gpr s 9 == 0) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x4f3
    (test_r64_r64_effect_step 0x1000004f0 0x4d 0xc9 (by decide) (by decide))
    (test_r64_r64_effect_exact 0x1000004f0 0x4d 0xc9 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have z : (CoreTransfer.status t).ZF = ((gpr s 9 &&& gpr s 9) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,z,BitVec.and_self]

theorem at4f3 (h : Compiled.Cursor parseCode origin s 0x4f3) :
    ∃ t, Compiled.Cursor parseCode origin t 0x4f7 ∧
      gpr t = setReg (gpr s) 15 (mergeGPR 8 (if cond s 4 then 1 else 0) (gpr s 15)) ∧
      cond t 4 = cond s 4 := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x4f7
    (X86Proofs.Lift.StepEffect.atFlags fun c => (setcc_r8_rex_effect_step 0x1000004f3 4 0x41 (by decide) 0xc7 (by decide) c))
    (X86Proofs.Lift.StepExact.atFlags fun c => (setcc_r8_rex_effect_exact 0x1000004f3 4 0x41 (by decide) 0xc7 (by decide) c))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · refine written (t := t) (s := s) (d := 15) e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 15,.rip]; simp; exact ne) rfl
  · have f : CoreTransfer.status t = CoreTransfer.status s :=
      e.agrees.agree .flags (by change _ ∉ [Component.reg 15,.rip]; decide) rfl
    rw [CoreTransfer.cond,CoreTransfer.cond,f]

theorem at4f7 [DataModel σ] (h : Compiled.Cursor parseCode origin s 0x4f7) :
    ∃ t, Compiled.Cursor parseCode origin t (if cond s 4 then 0x810 else 0x4fd) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := Compiled.exec h (if cond s 4 then 0x810 else 0x4fd)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000004f7) (jcc_rel32_effect_step 0x1000004f7 4 0x313) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000004f7) (jcc_rel32_effect_exact 0x1000004f7 4 0x313) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl
    (by change (if cond s 4 then pcAt 0x810 else pcAt 0x4fd) = _
        cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

end JobChannel.Controller
