import Harness.Proofs.Controller.ParseCode
import X86Proofs.Instructions.Branch.Triple
import X86Proofs.Instructions.Mov.Generated.RM.Triple
import X86Proofs.Instructions.Mov.Triple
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

theorem at524 (h : Compiled.Cursor parseCode origin s 0x524) :
    ∃ t, Compiled.Cursor parseCode origin t 0x526 ∧
      gpr t = setReg (gpr s) 1 ((dword s 1 ^^^ dword s 1).setWidth 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x526
    (xor_r32_r32_effect_step 0x100000524 0xc9 (by decide))
    (xor_r32_r32_effect_exact 0x100000524 0xc9 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl

theorem at526 (h : Compiled.Cursor parseCode origin s 0x526) :
    ∃ t, Compiled.Cursor parseCode origin t 0x528 ∧
      gpr t = gpr s ∧
      cond t 5 = !(octet s 1 == 0) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x528
    (test_r8_r8_effect_step 0x100000526 0xc9 (by decide) (by decide) (by decide))
    (test_r8_r8_effect_exact 0x100000526 0xc9 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have z : (CoreTransfer.status t).ZF = ((octet s 1 &&& octet s 1) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_5,z,BitVec.and_self]

theorem at528 [DataModel σ] (h : Compiled.Cursor parseCode origin s 0x528) :
    ∃ t, Compiled.Cursor parseCode origin t (if cond s 5 then 0x556 else 0x52a) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := Compiled.exec h (if cond s 5 then 0x556 else 0x52a)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000528) (jcc_rel8_effect_step 0x100000528 5 0x2c) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000528) (jcc_rel8_effect_exact 0x100000528 5 0x2c) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl
    (by change (if cond s 5 then pcAt 0x556 else pcAt 0x52a) = _
        cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem at52a [DataModel σ] [StackModel σ] (h : Compiled.Cursor parseCode origin s 0x52a) :
    ∃ t, Compiled.Cursor parseCode origin t 0x7ff ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x7ff
    (jmp_rel32_effect_step_data 0x10000052a 0x2d0 (Nat.lt_of_lt_of_le (by decide) h.wide))
    (jmp_rel32_effect_exact_data 0x10000052a 0x2d0 (Nat.lt_of_lt_of_le (by decide) h.wide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem at54a (h : Compiled.Cursor parseCode origin s 0x54a) :
    ∃ t, Compiled.Cursor parseCode origin t 0x54c ∧
      gpr t = setReg (gpr s) 1 ((dword s 1 ^^^ dword s 1).setWidth 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x54c
    (xor_r32_r32_effect_step 0x10000054a 0xc9 (by decide))
    (xor_r32_r32_effect_exact 0x10000054a 0xc9 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl

theorem at54c (h : Compiled.Cursor parseCode origin s 0x54c) :
    ∃ t, Compiled.Cursor parseCode origin t 0x54e ∧
      gpr t = setReg (gpr s) 3 ((dword s 2).setWidth 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x54e
    (mov_r32_r32_effect_step 0x10000054c 0xd3 (by decide))
    (mov_r32_r32_effect_exact 0x10000054c 0xd3 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 3) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 3,.rip]; simp; exact ne) rfl

theorem at54e (h : Compiled.Cursor parseCode origin s 0x54e) :
    ∃ t, Compiled.Cursor parseCode origin t 0x550 ∧
      gpr t = gpr s ∧
      cond t 4 = (octet s 1 == 0) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x550
    (test_r8_r8_effect_step 0x10000054e 0xc9 (by decide) (by decide) (by decide))
    (test_r8_r8_effect_exact 0x10000054e 0xc9 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have z : (CoreTransfer.status t).ZF = ((octet s 1 &&& octet s 1) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,z,BitVec.and_self]

theorem at550 [DataModel σ] (h : Compiled.Cursor parseCode origin s 0x550) :
    ∃ t, Compiled.Cursor parseCode origin t (if cond s 4 then 0x7ff else 0x556) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := Compiled.exec h (if cond s 4 then 0x7ff else 0x556)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000550) (jcc_rel32_effect_step 0x100000550 4 0x2a9) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000550) (jcc_rel32_effect_exact 0x100000550 4 0x2a9) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl
    (by change (if cond s 4 then pcAt 0x7ff else pcAt 0x556) = _
        cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem at602 [DataModel σ] [StackModel σ] (h : Compiled.Cursor parseCode origin s 0x602) :
    ∃ t, Compiled.Cursor parseCode origin t 0x7ff ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x7ff
    (jmp_rel32_effect_step_data 0x100000602 0x1f8 (Nat.lt_of_lt_of_le (by decide) h.wide))
    (jmp_rel32_effect_exact_data 0x100000602 0x1f8 (Nat.lt_of_lt_of_le (by decide) h.wide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem at649 [DataModel σ] (h : Compiled.Cursor parseCode origin s 0x649)
    (read : DataReadable s (gpr s 5 + (-44#64)) 4) :
    ∃ t, Compiled.Cursor parseCode origin t 0x64c ∧
      gpr t = setReg (gpr s) 6 ((memLoad s.external (gpr s 5 + (-44#64)) 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x64c
    (mov_r32_m32_low_effect_step_data 0x100000649 6 (.base 5 (.d8 0xd4)) (by decide) (by decide) (by decide))
    (mov_r32_m32_low_effect_exact_data 0x100000649 6 (.base 5 (.d8 0xd4)) (by decide) (by decide) (by decide))
    ⟨h.rip,read⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem at64c [DataModel σ] [StackModel σ] (h : Compiled.Cursor parseCode origin s 0x64c) :
    ∃ t, Compiled.Cursor parseCode origin t 0x7f1 ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x7f1
    (jmp_rel32_effect_step_data 0x10000064c 0x1a0 (Nat.lt_of_lt_of_le (by decide) h.wide))
    (jmp_rel32_effect_exact_data 0x10000064c 0x1a0 (Nat.lt_of_lt_of_le (by decide) h.wide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

end JobChannel.Controller
