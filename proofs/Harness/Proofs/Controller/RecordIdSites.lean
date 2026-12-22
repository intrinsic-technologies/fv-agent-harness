import Harness.Proofs.Controller.DriveCode
import X86Proofs.Instructions.Add.Generated.RR.Triple
import X86Proofs.Instructions.Branch.Triple
import X86Proofs.Instructions.Inc.Generated.R.Triple
import X86Proofs.Instructions.Lea.Triple
import X86Proofs.Instructions.Mov.Triple
import X86Proofs.Instructions.MovLoad.Triple
import X86Proofs.Instructions.Movzx.Generated.RM8.Triple
import X86Proofs.Instructions.Shl.Generated.R.Triple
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

variable {origin : X86.State σ} {ed : Edition}

theorem at8af (h : Compiled.Cursor (recordCode ed) origin s 0x8af) :
    ∃ t, Compiled.Cursor (recordCode ed) origin t 0x8b2 ∧
      gpr t = setReg (gpr s) 13 ((dword s 6).setWidth 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x8b2
    (mov_r32_r32_rex_effect_step 0x1000008af 0x41 0xf5 (by decide) (by decide))
    (mov_r32_r32_rex_effect_exact 0x1000008af 0x41 0xf5 (by decide) (by decide))
    h.rip rfl rfl rfl rfl (by rw [recordBase, recordLength]; decide)
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 13) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 13,.rip]; simp; exact ne) rfl

theorem at8b5 [DataModel σ] (h : Compiled.Cursor (recordCode ed) origin s 0x8b5)
    (read : DataReadable s (gpr s 15 + 4) 4) :
    ∃ t, Compiled.Cursor (recordCode ed) origin t 0x8b9 ∧
      gpr t = setReg (gpr s) 12 ((memLoad s.external (gpr s 15 + 4) 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x8b9
    (mov_r32_m32_effect_step_data 0x1000008b5 0x45 (by decide) 4 (.base 15 (.d8 0x4)) (by decide) (by decide) (by decide))
    (mov_r32_m32_effect_exact_data 0x1000008b5 0x45 (by decide) 4 (.base 15 (.d8 0x4)) (by decide) (by decide) (by decide))
    ⟨h.rip,read⟩ rfl rfl rfl rfl (by rw [recordBase, recordLength]; decide)
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 12) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 12,.rip]; simp; exact ne) rfl

theorem at8b9 (h : Compiled.Cursor (recordCode ed) origin s 0x8b9) :
    ∃ t, Compiled.Cursor (recordCode ed) origin t 0x8c0 ∧
      gpr t = setReg (gpr s) 7 (constantAt ed 0x1b3b) := by
  cases ed with
  | compact =>
      obtain ⟨t,go,e⟩ := Compiled.exec h 0x8c0
        (lea_r64_effect_step 0x1000008b9 0x48 (by decide) 7 (.rip 0x127b) (by decide) (by decide) (by decide))
        (lea_r64_effect_exact 0x1000008b9 0x48 (by decide) 7 (.rip 0x127b) (by decide) (by decide) (by decide))
        h.rip rfl rfl rfl rfl (by rw [recordBase, recordLength]; decide)
      refine ⟨t,go,?_⟩
      refine written (t := t) (s := s) (d := 7) e.writes ?_
      intro j ne
      exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl
  | extended =>
      obtain ⟨t,go,e⟩ := Compiled.exec h 0x8c0
        (lea_r64_effect_step 0x1000008b9 0x48 (by decide) 7 (.rip 0x146b) (by decide) (by decide) (by decide))
        (lea_r64_effect_exact 0x1000008b9 0x48 (by decide) 7 (.rip 0x146b) (by decide) (by decide) (by decide))
        h.rip rfl rfl rfl rfl (by rw [recordBase, recordLength]; decide)
      refine ⟨t,go,?_⟩
      refine written (t := t) (s := s) (d := 7) e.writes ?_
      intro j ne
      exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem at8c0 (h : Compiled.Cursor (recordCode ed) origin s 0x8c0) :
    ∃ t, Compiled.Cursor (recordCode ed) origin t 0x8c5 ∧
      gpr t = setReg (gpr s) 6 0x24 := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x8c5
    (mov_r32_imm32_effect_step 0x1000008c0 0xbe (by decide) 0x24)
    (mov_r32_imm32_effect_exact 0x1000008c0 0xbe (by decide) 0x24)
    h.rip rfl rfl rfl rfl (by rw [recordBase, recordLength]; decide)
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem at8ca (h : Compiled.Cursor (recordCode ed) origin s 0x8ca) :
    ∃ t, Compiled.Cursor (recordCode ed) origin t 0x8cc ∧
      gpr t = gpr s ∧
      cond t 4 = (dword s 0 == 0) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x8cc
    (test_r32_r32_effect_step 0x1000008ca 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x1000008ca 0xc0 (by decide))
    h.rip rfl rfl rfl rfl (by rw [recordBase, recordLength]; decide)
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have z : (CoreTransfer.status t).ZF = ((dword s 0 &&& dword s 0) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,z,BitVec.and_self]

theorem at8cc [DataModel σ] (h : Compiled.Cursor (recordCode ed) origin s 0x8cc) :
    ∃ t, Compiled.Cursor (recordCode ed) origin t (if cond s 4 then 0x9da else 0x8d2) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := Compiled.exec h (if cond s 4 then 0x9da else 0x8d2)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000008cc) (jcc_rel32_effect_step 0x1000008cc 4 0x108) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000008cc) (jcc_rel32_effect_exact 0x1000008cc 4 0x108) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl
    (by change (if cond s 4 then pcAt 0x9da else pcAt 0x8d2) = _
        cases cond s 4 <;> rfl) (by rw [recordBase, recordLength]; decide)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem at8d2 (h : Compiled.Cursor (recordCode ed) origin s 0x8d2) :
    ∃ t, Compiled.Cursor (recordCode ed) origin t 0x8d5 ∧
      gpr t = setReg (gpr s) 0 (gpr s 12) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x8d5
    (mov_r64_r64_effect_step 0x1000008d2 0x4c 0xe0 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x1000008d2 0x4c 0xe0 (by decide) (by decide))
    h.rip rfl rfl rfl rfl (by rw [recordBase, recordLength]; decide)
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem at8d5 (h : Compiled.Cursor (recordCode ed) origin s 0x8d5) :
    ∃ t, Compiled.Cursor (recordCode ed) origin t 0x8d9 ∧
      gpr t = setReg (gpr s) 0 (gpr s 0 <<< 6) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x8d9
    (shl_r64_imm8_effect_step 0x1000008d5 0x48 0xe0 0x6 (by decide) (by decide) (by decide))
    (shl_r64_imm8_effect_exact 0x1000008d5 0x48 0xe0 0x6 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl (by rw [recordBase, recordLength]; decide)
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem at8d9 (h : Compiled.Cursor (recordCode ed) origin s 0x8d9) :
    ∃ t, Compiled.Cursor (recordCode ed) origin t 0x8e0 ∧
      gpr t = setReg (gpr s) 1 idsAddr := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x8e0
    (lea_r64_effect_step 0x1000008d9 0x48 (by decide) 1 (.rip 0x3057c0) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x1000008d9 0x48 (by decide) 1 (.rip 0x3057c0) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl (by rw [recordBase, recordLength]; decide)
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem at8e0 (h : Compiled.Cursor (recordCode ed) origin s 0x8e0) :
    ∃ t, Compiled.Cursor (recordCode ed) origin t 0x8e4 ∧
      gpr t = setReg (gpr s) 3 (gpr s 1 + (gpr s 12 <<< 0) + 0) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x8e4
    (lea_r64_effect_step 0x1000008e0 0x4a (by decide) 3 (.sib 1 (some 12) 0 .none) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x1000008e0 0x4a (by decide) 3 (.sib 1 (some 12) 0 .none) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl (by rw [recordBase, recordLength]; decide)
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 3) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 3,.rip]; simp; exact ne) rfl

theorem at8e4 (h : Compiled.Cursor (recordCode ed) origin s 0x8e4) :
    ∃ t, Compiled.Cursor (recordCode ed) origin t 0x8e7 ∧
      gpr t = setReg (gpr s) 3 (gpr s 3 + gpr s 0) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x8e7
    (add_r64_r64_effect_step 0x1000008e4 0x48 0xc3 (by decide) (by decide))
    (add_r64_r64_effect_exact 0x1000008e4 0x48 0xc3 (by decide) (by decide))
    h.rip rfl rfl rfl rfl (by rw [recordBase, recordLength]; decide)
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 3) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 3,.flags,.rip]; simp; exact ne) rfl

theorem at8e7 (h : Compiled.Cursor (recordCode ed) origin s 0x8e7) :
    ∃ t, Compiled.Cursor (recordCode ed) origin t 0x8ea ∧
      gpr t = setReg (gpr s) 0 (gpr s 0 + gpr s 12) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x8ea
    (add_r64_r64_effect_step 0x1000008e7 0x4c 0xe0 (by decide) (by decide))
    (add_r64_r64_effect_exact 0x1000008e7 0x4c 0xe0 (by decide) (by decide))
    h.rip rfl rfl rfl rfl (by rw [recordBase, recordLength]; decide)
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem at8ea (h : Compiled.Cursor (recordCode ed) origin s 0x8ea) :
    ∃ t, Compiled.Cursor (recordCode ed) origin t 0x8ee ∧
      gpr t = setReg (gpr s) 12 (gpr s 1 + (gpr s 0 <<< 0) + 0) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x8ee
    (lea_r64_effect_step 0x1000008ea 0x4c (by decide) 4 (.sib 1 (some 0) 0 .none) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x1000008ea 0x4c (by decide) 4 (.sib 1 (some 0) 0 .none) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl (by rw [recordBase, recordLength]; decide)
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 12) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 12,.rip]; simp; exact ne) rfl

theorem at8ee (h : Compiled.Cursor (recordCode ed) origin s 0x8ee) :
    ∃ t, Compiled.Cursor (recordCode ed) origin t 0x8f1 ∧
      gpr t = setReg (gpr s) 12 (gpr s 12 + 1) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x8f1
    (inc_r64_effect_step 0x1000008ee 0x49 0xc4 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x1000008ee 0x49 0xc4 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl (by rw [recordBase, recordLength]; decide)
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 12) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 12,.flags,.rip]; simp; exact ne) rfl

theorem at8f1 [DataModel σ] (h : Compiled.Cursor (recordCode ed) origin s 0x8f1)
    (read : DataReadable s (gpr s 3 + 0) 1) :
    ∃ t, Compiled.Cursor (recordCode ed) origin t 0x8f4 ∧
      gpr t = setReg (gpr s) 6 ((memLoad s.external (gpr s 3 + 0) 8).setWidth 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x8f4
    (movzx_r32_m8_effect_step_data 0x1000008f1 6 (.base 3 .none) (by decide) (by decide) (by decide))
    (movzx_r32_m8_effect_exact_data 0x1000008f1 6 (.base 3 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,read⟩ rfl rfl rfl rfl (by rw [recordBase, recordLength]; decide)
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem at8f4 (h : Compiled.Cursor (recordCode ed) origin s 0x8f4) :
    ∃ t, Compiled.Cursor (recordCode ed) origin t 0x8f7 ∧
      gpr t = setReg (gpr s) 7 (gpr s 12) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x8f7
    (mov_r64_r64_effect_step 0x1000008f4 0x4c 0xe7 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x1000008f4 0x4c 0xe7 (by decide) (by decide))
    h.rip rfl rfl rfl rfl (by rw [recordBase, recordLength]; decide)
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem at8fc (h : Compiled.Cursor (recordCode ed) origin s 0x8fc) :
    ∃ t, Compiled.Cursor (recordCode ed) origin t 0x8fe ∧
      gpr t = gpr s ∧
      cond t 4 = (dword s 0 == 0) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x8fe
    (test_r32_r32_effect_step 0x1000008fc 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x1000008fc 0xc0 (by decide))
    h.rip rfl rfl rfl rfl (by rw [recordBase, recordLength]; decide)
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have z : (CoreTransfer.status t).ZF = ((dword s 0 &&& dword s 0) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,z,BitVec.and_self]

theorem at8fe [DataModel σ] (h : Compiled.Cursor (recordCode ed) origin s 0x8fe) :
    ∃ t, Compiled.Cursor (recordCode ed) origin t (if cond s 4 then 0x9da else 0x904) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := Compiled.exec h (if cond s 4 then 0x9da else 0x904)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000008fe) (jcc_rel32_effect_step 0x1000008fe 4 0xd6) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000008fe) (jcc_rel32_effect_exact 0x1000008fe 4 0xd6) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl
    (by change (if cond s 4 then pcAt 0x9da else pcAt 0x904) = _
        cases cond s 4 <;> rfl) (by rw [recordBase, recordLength]; decide)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

end JobChannel.Controller
