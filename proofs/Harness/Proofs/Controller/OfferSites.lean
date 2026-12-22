import Harness.Proofs.Controller.FirstCode
import X86Proofs.Instructions.Branch.Triple
import X86Proofs.Instructions.Lea.Triple
import X86Proofs.Instructions.Mov.Triple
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

theorem ate4 (h : Compiled.Cursor sendCode origin s 0xe4) :
    ∃ t, Compiled.Cursor sendCode origin t 0xe9 ∧
      gpr t = setReg (gpr s) 7 0x1 := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0xe9
    (mov_r32_imm32_effect_step 0x1000000e4 0xbf (by decide) 0x1)
    (mov_r32_imm32_effect_exact 0x1000000e4 0xbf (by decide) 0x1)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem ate9 (h : Compiled.Cursor sendCode origin s 0xe9) :
    ∃ t, Compiled.Cursor sendCode origin t 0xee ∧
      gpr t = setReg (gpr s) 2 0x5 := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0xee
    (mov_r32_imm32_effect_step 0x1000000e9 0xba (by decide) 0x5)
    (mov_r32_imm32_effect_exact 0x1000000e9 0xba (by decide) 0x5)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem atf3 (h : Compiled.Cursor sendCode origin s 0xf3) :
    ∃ t, Compiled.Cursor sendCode origin t 0xf5 ∧
      gpr t = setReg (gpr s) 1 ((dword s 0).setWidth 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0xf5
    (mov_r32_r32_effect_step 0x1000000f3 0xc1 (by decide))
    (mov_r32_r32_effect_exact 0x1000000f3 0xc1 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem atf5 (h : Compiled.Cursor sendCode origin s 0xf5) :
    ∃ t, Compiled.Cursor sendCode origin t 0xfb ∧
      gpr t = setReg (gpr s) 13 0x2 := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0xfb
    (mov_r32_imm32_rex_effect_step 0x1000000f5 0x41 0xbd (by decide) (by decide) 0x2)
    (mov_r32_imm32_rex_effect_exact 0x1000000f5 0x41 0xbd (by decide) (by decide) 0x2)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 13) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 13,.rip]; simp; exact ne) rfl

theorem atfb (h : Compiled.Cursor sendCode origin s 0xfb) :
    ∃ t, Compiled.Cursor sendCode origin t 0x100 ∧
      gpr t = setReg (gpr s) 0 0x2 := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x100
    (mov_r32_imm32_effect_step 0x1000000fb 0xb8 (by decide) 0x2)
    (mov_r32_imm32_effect_exact 0x1000000fb 0xb8 (by decide) 0x2)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem at100 (h : Compiled.Cursor sendCode origin s 0x100) :
    ∃ t, Compiled.Cursor sendCode origin t 0x102 ∧
      gpr t = gpr s ∧
      cond t 4 = (dword s 1 == 0) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x102
    (test_r32_r32_effect_step 0x100000100 0xc9 (by decide))
    (test_r32_r32_effect_exact 0x100000100 0xc9 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have z : (CoreTransfer.status t).ZF = ((dword s 1 &&& dword s 1) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,z,BitVec.and_self]

theorem at102 [DataModel σ] (h : Compiled.Cursor sendCode origin s 0x102) :
    ∃ t, Compiled.Cursor sendCode origin t (if cond s 4 then 0x110 else 0x104) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := Compiled.exec h (if cond s 4 then 0x110 else 0x104)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000102) (jcc_rel8_effect_step 0x100000102 4 0xc) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000102) (jcc_rel8_effect_exact 0x100000102 4 0xc) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl
    (by change (if cond s 4 then pcAt 0x110 else pcAt 0x104) = _
        cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem at104 (h : Compiled.Cursor sendCode origin s 0x104) :
    ∃ t, Compiled.Cursor sendCode origin t 0x106 ∧
      gpr t = gpr s ∧
      cond t 5 = !(dword s 0 == 0) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x106
    (test_r32_r32_effect_step 0x100000104 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x100000104 0xc0 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have z : (CoreTransfer.status t).ZF = ((dword s 0 &&& dword s 0) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_5,z,BitVec.and_self]

theorem at106 [DataModel σ] (h : Compiled.Cursor sendCode origin s 0x106) :
    ∃ t, Compiled.Cursor sendCode origin t (if cond s 5 then 0x1b9 else 0x10c) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := Compiled.exec h (if cond s 5 then 0x1b9 else 0x10c)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000106) (jcc_rel32_effect_step 0x100000106 5 0xad) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000106) (jcc_rel32_effect_exact 0x100000106 5 0xad) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl
    (by change (if cond s 5 then pcAt 0x1b9 else pcAt 0x10c) = _
        cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem at110 (h : Compiled.Cursor sendCode origin s 0x110) :
    ∃ t, Compiled.Cursor sendCode origin t 0x115 ∧
      gpr t = setReg (gpr s) 7 0x1 := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x115
    (mov_r32_imm32_effect_step 0x100000110 0xbf (by decide) 0x1)
    (mov_r32_imm32_effect_exact 0x100000110 0xbf (by decide) 0x1)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem at115 (h : Compiled.Cursor sendCode origin s 0x115) :
    ∃ t, Compiled.Cursor sendCode origin t 0x11c ∧
      gpr t = setReg (gpr s) 6 0x100002010 := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x11c
    (lea_r64_effect_step 0x100000115 0x48 (by decide) 6 (.rip 0x1ef4) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100000115 0x48 (by decide) 6 (.rip 0x1ef4) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem at11c (h : Compiled.Cursor sendCode origin s 0x11c) :
    ∃ t, Compiled.Cursor sendCode origin t 0x11f ∧
      gpr t = setReg (gpr s) 2 ((dword s 14).setWidth 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x11f
    (mov_r32_r32_rex_effect_step 0x10000011c 0x44 0xf2 (by decide) (by decide))
    (mov_r32_r32_rex_effect_exact 0x10000011c 0x44 0xf2 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem at124 (h : Compiled.Cursor sendCode origin s 0x124) :
    ∃ t, Compiled.Cursor sendCode origin t 0x126 ∧
      gpr t = gpr s ∧
      cond t 5 = !(dword s 0 == 0) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x126
    (test_r32_r32_effect_step 0x100000124 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x100000124 0xc0 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have z : (CoreTransfer.status t).ZF = ((dword s 0 &&& dword s 0) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_5,z,BitVec.and_self]

theorem at126 [DataModel σ] (h : Compiled.Cursor sendCode origin s 0x126) :
    ∃ t, Compiled.Cursor sendCode origin t (if cond s 5 then 0x1b9 else 0x12c) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := Compiled.exec h (if cond s 5 then 0x1b9 else 0x12c)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000126) (jcc_rel32_effect_step 0x100000126 5 0x8d) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000126) (jcc_rel32_effect_exact 0x100000126 5 0x8d) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl
    (by change (if cond s 5 then pcAt 0x1b9 else pcAt 0x12c) = _
        cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

end JobChannel.Controller
