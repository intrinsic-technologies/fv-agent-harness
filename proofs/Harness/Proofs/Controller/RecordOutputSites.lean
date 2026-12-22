import Harness.Proofs.Controller.DriveCode
import X86Proofs.Instructions.Add.Generated.Imm8.Triple
import X86Proofs.Instructions.Branch.Triple
import X86Proofs.Instructions.Lea.Triple
import X86Proofs.Instructions.Mov.Generated.RM.Triple
import X86Proofs.Instructions.Mov.Triple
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

variable {origin : X86.State σ} {ed : Edition}

theorem at9a3 (h : Compiled.Cursor (recordCode ed) origin s 0x9a3) :
    ∃ t, Compiled.Cursor (recordCode ed) origin t 0x9a6 ∧
      gpr t = gpr s ∧
      cond t 4 = (dword s 13 == 0) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x9a6
    (test_r32_r32_rex_effect_step 0x1000009a3 0x45 0xed (by decide) (by decide))
    (test_r32_r32_rex_effect_exact 0x1000009a3 0x45 0xed (by decide) (by decide))
    h.rip rfl rfl rfl rfl (by rw [recordBase, recordLength]; decide)
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have z : (CoreTransfer.status t).ZF = ((dword s 13 &&& dword s 13) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,z,BitVec.and_self]

theorem at9a6 [DataModel σ] (h : Compiled.Cursor (recordCode ed) origin s 0x9a6) :
    ∃ t, Compiled.Cursor (recordCode ed) origin t (if cond s 4 then 0x9b6 else 0x9a8) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := Compiled.exec h (if cond s 4 then 0x9b6 else 0x9a8)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000009a6) (jcc_rel8_effect_step 0x1000009a6 4 0xe) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000009a6) (jcc_rel8_effect_exact 0x1000009a6 4 0xe) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl
    (by change (if cond s 4 then pcAt 0x9b6 else pcAt 0x9a8) = _
        cases cond s 4 <;> rfl) (by rw [recordBase, recordLength]; decide)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem at9a8 (h : Compiled.Cursor (recordCode ed) origin s 0x9a8) :
    ∃ t, Compiled.Cursor (recordCode ed) origin t 0x9aa ∧
      gpr t = setReg (gpr s) 7 ((dword s 7 ^^^ dword s 7).setWidth 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x9aa
    (xor_r32_r32_effect_step 0x1000009a8 0xff (by decide))
    (xor_r32_r32_effect_exact 0x1000009a8 0xff (by decide))
    h.rip rfl rfl rfl rfl (by rw [recordBase, recordLength]; decide)
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.flags,.rip]; simp; exact ne) rfl

theorem at9aa (h : Compiled.Cursor (recordCode ed) origin s 0x9aa) :
    ∃ t, Compiled.Cursor (recordCode ed) origin t 0x9af ∧
      gpr t = setReg (gpr s) 6 0x18000 := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x9af
    (mov_r32_imm32_effect_step 0x1000009aa 0xbe (by decide) 0x18000)
    (mov_r32_imm32_effect_exact 0x1000009aa 0xbe (by decide) 0x18000)
    h.rip rfl rfl rfl rfl (by rw [recordBase, recordLength]; decide)
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem at9b4 [DataModel σ] [StackModel σ] (h : Compiled.Cursor (recordCode ed) origin s 0x9b4) :
    ∃ t, Compiled.Cursor (recordCode ed) origin t 0x9c5 ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x9c5
    (jmp_rel8_effect_step_data 0x1000009b4 0xf (Nat.lt_of_lt_of_le (by decide) h.wide))
    (jmp_rel8_effect_exact_data 0x1000009b4 0xf (Nat.lt_of_lt_of_le (by decide) h.wide))
    h.rip rfl rfl rfl rfl (by rw [recordBase, recordLength]; decide)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem at9b6 (h : Compiled.Cursor (recordCode ed) origin s 0x9b6) :
    ∃ t, Compiled.Cursor (recordCode ed) origin t 0x9bd ∧
      gpr t = setReg (gpr s) 7 resultAddr := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x9bd
    (lea_r64_effect_step 0x1000009b6 0x48 (by decide) 7 (.rip 0x3016d3) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x1000009b6 0x48 (by decide) 7 (.rip 0x3016d3) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl (by rw [recordBase, recordLength]; decide)
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem at9bd [DataModel σ] (h : Compiled.Cursor (recordCode ed) origin s 0x9bd)
    (read : DataReadable s (gpr s 5 + (-44#64)) 4) :
    ∃ t, Compiled.Cursor (recordCode ed) origin t 0x9c0 ∧
      gpr t = setReg (gpr s) 6 ((memLoad s.external (gpr s 5 + (-44#64)) 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x9c0
    (mov_r32_m32_low_effect_step_data 0x1000009bd 6 (.base 5 (.d8 0xd4)) (by decide) (by decide) (by decide))
    (mov_r32_m32_low_effect_exact_data 0x1000009bd 6 (.base 5 (.d8 0xd4)) (by decide) (by decide) (by decide))
    ⟨h.rip,read⟩ rfl rfl rfl rfl (by rw [recordBase, recordLength]; decide)
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem at9c5 (h : Compiled.Cursor (recordCode ed) origin s 0x9c5) :
    ∃ t, Compiled.Cursor (recordCode ed) origin t 0x9c7 ∧
      gpr t = gpr s ∧
      cond t 4 = (dword s 0 == 0) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x9c7
    (test_r32_r32_effect_step 0x1000009c5 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x1000009c5 0xc0 (by decide))
    h.rip rfl rfl rfl rfl (by rw [recordBase, recordLength]; decide)
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have z : (CoreTransfer.status t).ZF = ((dword s 0 &&& dword s 0) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,z,BitVec.and_self]

theorem at9c7 [DataModel σ] (h : Compiled.Cursor (recordCode ed) origin s 0x9c7) :
    ∃ t, Compiled.Cursor (recordCode ed) origin t (if cond s 4 then 0x9da else 0x9c9) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := Compiled.exec h (if cond s 4 then 0x9da else 0x9c9)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000009c7) (jcc_rel8_effect_step 0x1000009c7 4 0x11) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000009c7) (jcc_rel8_effect_exact 0x1000009c7 4 0x11) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl
    (by change (if cond s 4 then pcAt 0x9da else pcAt 0x9c9) = _
        cases cond s 4 <;> rfl) (by rw [recordBase, recordLength]; decide)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem at9c9 (h : Compiled.Cursor (recordCode ed) origin s 0x9c9) :
    ∃ t, Compiled.Cursor (recordCode ed) origin t 0x9d0 ∧
      gpr t = setReg (gpr s) 7 (constantAt ed 0x1ad4) := by
  cases ed with
  | compact =>
      obtain ⟨t,go,e⟩ := Compiled.exec h 0x9d0
        (lea_r64_effect_step 0x1000009c9 0x48 (by decide) 7 (.rip 0x1104) (by decide) (by decide) (by decide))
        (lea_r64_effect_exact 0x1000009c9 0x48 (by decide) 7 (.rip 0x1104) (by decide) (by decide) (by decide))
        h.rip rfl rfl rfl rfl (by rw [recordBase, recordLength]; decide)
      refine ⟨t,go,?_⟩
      refine written (t := t) (s := s) (d := 7) e.writes ?_
      intro j ne
      exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl
  | extended =>
      obtain ⟨t,go,e⟩ := Compiled.exec h 0x9d0
        (lea_r64_effect_step 0x1000009c9 0x48 (by decide) 7 (.rip 0x12f4) (by decide) (by decide) (by decide))
        (lea_r64_effect_exact 0x1000009c9 0x48 (by decide) 7 (.rip 0x12f4) (by decide) (by decide) (by decide))
        h.rip rfl rfl rfl rfl (by rw [recordBase, recordLength]; decide)
      refine ⟨t,go,?_⟩
      refine written (t := t) (s := s) (d := 7) e.writes ?_
      intro j ne
      exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem at9d0 (h : Compiled.Cursor (recordCode ed) origin s 0x9d0) :
    ∃ t, Compiled.Cursor (recordCode ed) origin t 0x9d5 ∧
      gpr t = setReg (gpr s) 6 0x2 := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x9d5
    (mov_r32_imm32_effect_step 0x1000009d0 0xbe (by decide) 0x2)
    (mov_r32_imm32_effect_exact 0x1000009d0 0xbe (by decide) 0x2)
    h.rip rfl rfl rfl rfl (by rw [recordBase, recordLength]; decide)
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem at9d5 [DataModel σ] [StackModel σ] (h : Compiled.Cursor (recordCode ed) origin s 0x9d5) :
    ∃ t, Compiled.Cursor (recordCode ed) origin t 0x89c ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x89c
    (jmp_rel32_effect_step_data 0x1000009d5 0xfffffec2 (Nat.lt_of_lt_of_le (by decide) h.wide))
    (jmp_rel32_effect_exact_data 0x1000009d5 0xfffffec2 (Nat.lt_of_lt_of_le (by decide) h.wide))
    h.rip rfl rfl rfl rfl (by rw [recordBase, recordLength]; decide)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem at9da (h : Compiled.Cursor (recordCode ed) origin s 0x9da) :
    ∃ t, Compiled.Cursor (recordCode ed) origin t 0x9dc ∧
      gpr t = setReg (gpr s) 0 ((dword s 0 ^^^ dword s 0).setWidth 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x9dc
    (xor_r32_r32_effect_step 0x1000009da 0xc0 (by decide))
    (xor_r32_r32_effect_exact 0x1000009da 0xc0 (by decide))
    h.rip rfl rfl rfl rfl (by rw [recordBase, recordLength]; decide)
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem at9dc (h : Compiled.Cursor (recordCode ed) origin s 0x9dc) :
    ∃ t, Compiled.Cursor (recordCode ed) origin t 0x9e0 ∧
      gpr t = setReg (gpr s) 4 (gpr s 4 + 8) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x9e0
    (add_r64_imm8_effect_step 0x1000009dc 0x48 0xc4 0x8 (by decide) (by decide) (by decide))
    (add_r64_imm8_effect_exact 0x1000009dc 0x48 0xc4 0x8 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl (by rw [recordBase, recordLength]; decide)
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 4) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 4,.flags,.rip]; simp; exact ne) rfl

end JobChannel.Controller
