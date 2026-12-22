import Harness.Proofs.Controller.DriveCode
import X86Proofs.Instructions.Branch.Triple
import X86Proofs.Instructions.Lea.Triple
import X86Proofs.Instructions.Mov.Triple
import X86Proofs.Instructions.NopMem.Triple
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

theorem at3ce (h : Compiled.Cursor dispatchCode origin s 0x3ce) :
    ∃ t, Compiled.Cursor dispatchCode origin t 0x3d3 ∧
      gpr t = setReg (gpr s) 7 0x2 := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x3d3
    (mov_r32_imm32_effect_step 0x1000003ce 0xbf (by decide) 0x2)
    (mov_r32_imm32_effect_exact 0x1000003ce 0xbf (by decide) 0x2)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem at3d3 (h : Compiled.Cursor dispatchCode origin s 0x3d3) :
    ∃ t, Compiled.Cursor dispatchCode origin t 0x3da ∧
      gpr t = setReg (gpr s) 6 resultAddr := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x3da
    (lea_r64_effect_step 0x1000003d3 0x48 (by decide) 6 (.rip 0x301cb6) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x1000003d3 0x48 (by decide) 6 (.rip 0x301cb6) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem at3da (h : Compiled.Cursor dispatchCode origin s 0x3da) :
    ∃ t, Compiled.Cursor dispatchCode origin t 0x3dd ∧
      gpr t = setReg (gpr s) 2 ((dword s 15).setWidth 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x3dd
    (mov_r32_r32_rex_effect_step 0x1000003da 0x44 0xfa (by decide) (by decide))
    (mov_r32_r32_rex_effect_exact 0x1000003da 0x44 0xfa (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem at3e2 (h : Compiled.Cursor dispatchCode origin s 0x3e2) :
    ∃ t, Compiled.Cursor dispatchCode origin t 0x3e4 ∧
      gpr t = setReg (gpr s) 2 ((dword s 0).setWidth 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x3e4
    (mov_r32_r32_effect_step 0x1000003e2 0xc2 (by decide))
    (mov_r32_r32_effect_exact 0x1000003e2 0xc2 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem at3e4 (h : Compiled.Cursor dispatchCode origin s 0x3e4) :
    ∃ t, Compiled.Cursor dispatchCode origin t 0x3e6 ∧
      gpr t = gpr s ∧
      cond t 4 = (dword s 2 == 0) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x3e6
    (test_r32_r32_effect_step 0x1000003e4 0xd2 (by decide))
    (test_r32_r32_effect_exact 0x1000003e4 0xd2 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have z : (CoreTransfer.status t).ZF = ((dword s 2 &&& dword s 2) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,z,BitVec.and_self]

theorem at3e6 [DataModel σ] (h : Compiled.Cursor dispatchCode origin s 0x3e6) :
    ∃ t, Compiled.Cursor dispatchCode origin t (if cond s 4 then 0x40d else 0x3e8) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := Compiled.exec h (if cond s 4 then 0x40d else 0x3e8)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000003e6) (jcc_rel8_effect_step 0x1000003e6 4 0x25) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000003e6) (jcc_rel8_effect_exact 0x1000003e6 4 0x25) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl
    (by change (if cond s 4 then pcAt 0x40d else pcAt 0x3e8) = _
        cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem at3e8 (h : Compiled.Cursor dispatchCode origin s 0x3e8) :
    ∃ t, Compiled.Cursor dispatchCode origin t 0x3eb ∧
      gpr t = setReg (gpr s) 15 ((dword s 15 ^^^ dword s 15).setWidth 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x3eb
    (xor_r32_r32_rex_effect_step 0x1000003e8 0x45 0xff (by decide) (by decide))
    (xor_r32_r32_rex_effect_exact 0x1000003e8 0x45 0xff (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 15) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 15,.flags,.rip]; simp; exact ne) rfl

theorem at3eb (h : Compiled.Cursor dispatchCode origin s 0x3eb) :
    ∃ t, Compiled.Cursor dispatchCode origin t 0x3f0 ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x3f0
    (nop_m_effect_step 0x1000003eb [] (by decide) (by decide) (.sib 0 (some 0) 0 (.d8 0x0)) (by decide) (by decide) (by decide))
    (nop_m_effect_exact 0x1000003eb [] (by decide) (by decide) (.sib 0 (some 0) 0 (.d8 0x0)) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem at3f0 (h : Compiled.Cursor dispatchCode origin s 0x3f0) :
    ∃ t, Compiled.Cursor dispatchCode origin t 0x3f3 ∧
      gpr t = gpr s ∧
      cond t 4 = (octet s 15 == 0) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x3f3
    (test_r8_r8_rex_effect_step 0x1000003f0 0x45 0xff (by decide) (by decide))
    (test_r8_r8_rex_effect_exact 0x1000003f0 0x45 0xff (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have z : (CoreTransfer.status t).ZF = ((octet s 15 &&& octet s 15) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,z,BitVec.and_self]

theorem at3f3 [DataModel σ] (h : Compiled.Cursor dispatchCode origin s 0x3f3) :
    ∃ t, Compiled.Cursor dispatchCode origin t (if cond s 4 then 0x438 else 0x3f5) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := Compiled.exec h (if cond s 4 then 0x438 else 0x3f5)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000003f3) (jcc_rel8_effect_step 0x1000003f3 4 0x43) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000003f3) (jcc_rel8_effect_exact 0x1000003f3 4 0x43) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl
    (by change (if cond s 4 then pcAt 0x438 else pcAt 0x3f5) = _
        cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

end JobChannel.Controller
