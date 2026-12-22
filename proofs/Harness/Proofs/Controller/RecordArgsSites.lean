import Harness.Proofs.Controller.DriveCode
import X86Proofs.Instructions.Branch.Triple
import X86Proofs.Instructions.Lea.Triple
import X86Proofs.Instructions.Mov.Triple
import X86Proofs.Instructions.MovLoad.Triple
import X86Proofs.Instructions.Movzx.Generated.RM8.Triple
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

theorem at952 (h : Compiled.Cursor (recordCode ed) origin s 0x952) :
    ∃ t, Compiled.Cursor (recordCode ed) origin t 0x954 ∧
      gpr t = gpr s ∧
      cond t 4 = (dword s 0 == 0) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x954
    (test_r32_r32_effect_step 0x100000952 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x100000952 0xc0 (by decide))
    h.rip rfl rfl rfl rfl (by rw [recordBase, recordLength]; decide)
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have z : (CoreTransfer.status t).ZF = ((dword s 0 &&& dword s 0) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,z,BitVec.and_self]

theorem at954 [DataModel σ] (h : Compiled.Cursor (recordCode ed) origin s 0x954) :
    ∃ t, Compiled.Cursor (recordCode ed) origin t (if cond s 4 then 0x9da else 0x95a) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := Compiled.exec h (if cond s 4 then 0x9da else 0x95a)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000954) (jcc_rel32_effect_step 0x100000954 4 0x80) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000954) (jcc_rel32_effect_exact 0x100000954 4 0x80) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl
    (by change (if cond s 4 then pcAt 0x9da else pcAt 0x95a) = _
        cases cond s 4 <;> rfl) (by rw [recordBase, recordLength]; decide)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem at95a [DataModel σ] (h : Compiled.Cursor (recordCode ed) origin s 0x95a)
    (read : DataReadable s (gpr s 15 + 12) 4) :
    ∃ t, Compiled.Cursor (recordCode ed) origin t 0x95e ∧
      gpr t = setReg (gpr s) 6 ((memLoad s.external (gpr s 15 + 12) 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x95e
    (mov_r32_m32_effect_step_data 0x10000095a 0x41 (by decide) 6 (.base 15 (.d8 0xc)) (by decide) (by decide) (by decide))
    (mov_r32_m32_effect_exact_data 0x10000095a 0x41 (by decide) 6 (.base 15 (.d8 0xc)) (by decide) (by decide) (by decide))
    ⟨h.rip,read⟩ rfl rfl rfl rfl (by rw [recordBase, recordLength]; decide)
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem at95e (h : Compiled.Cursor (recordCode ed) origin s 0x95e) :
    ∃ t, Compiled.Cursor (recordCode ed) origin t 0x961 ∧
      gpr t = setReg (gpr s) 7 (gpr s 14) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x961
    (mov_r64_r64_effect_step 0x10000095e 0x4c 0xf7 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x10000095e 0x4c 0xf7 (by decide) (by decide))
    h.rip rfl rfl rfl rfl (by rw [recordBase, recordLength]; decide)
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem at966 (h : Compiled.Cursor (recordCode ed) origin s 0x966) :
    ∃ t, Compiled.Cursor (recordCode ed) origin t 0x968 ∧
      gpr t = gpr s ∧
      cond t 4 = (dword s 0 == 0) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x968
    (test_r32_r32_effect_step 0x100000966 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x100000966 0xc0 (by decide))
    h.rip rfl rfl rfl rfl (by rw [recordBase, recordLength]; decide)
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have z : (CoreTransfer.status t).ZF = ((dword s 0 &&& dword s 0) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,z,BitVec.and_self]

theorem at968 [DataModel σ] (h : Compiled.Cursor (recordCode ed) origin s 0x968) :
    ∃ t, Compiled.Cursor (recordCode ed) origin t (if cond s 4 then 0x9da else 0x96a) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := Compiled.exec h (if cond s 4 then 0x9da else 0x96a)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000968) (jcc_rel8_effect_step 0x100000968 4 0x70) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000968) (jcc_rel8_effect_exact 0x100000968 4 0x70) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl
    (by change (if cond s 4 then pcAt 0x9da else pcAt 0x96a) = _
        cases cond s 4 <;> rfl) (by rw [recordBase, recordLength]; decide)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem at96a (h : Compiled.Cursor (recordCode ed) origin s 0x96a) :
    ∃ t, Compiled.Cursor (recordCode ed) origin t 0x971 ∧
      gpr t = setReg (gpr s) 7 (constantAt ed 0x1b6b) := by
  cases ed with
  | compact =>
      obtain ⟨t,go,e⟩ := Compiled.exec h 0x971
        (lea_r64_effect_step 0x10000096a 0x48 (by decide) 7 (.rip 0x11fa) (by decide) (by decide) (by decide))
        (lea_r64_effect_exact 0x10000096a 0x48 (by decide) 7 (.rip 0x11fa) (by decide) (by decide) (by decide))
        h.rip rfl rfl rfl rfl (by rw [recordBase, recordLength]; decide)
      refine ⟨t,go,?_⟩
      refine written (t := t) (s := s) (d := 7) e.writes ?_
      intro j ne
      exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl
  | extended =>
      obtain ⟨t,go,e⟩ := Compiled.exec h 0x971
        (lea_r64_effect_step 0x10000096a 0x48 (by decide) 7 (.rip 0x13ea) (by decide) (by decide) (by decide))
        (lea_r64_effect_exact 0x10000096a 0x48 (by decide) 7 (.rip 0x13ea) (by decide) (by decide) (by decide))
        h.rip rfl rfl rfl rfl (by rw [recordBase, recordLength]; decide)
      refine ⟨t,go,?_⟩
      refine written (t := t) (s := s) (d := 7) e.writes ?_
      intro j ne
      exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem at971 (h : Compiled.Cursor (recordCode ed) origin s 0x971) :
    ∃ t, Compiled.Cursor (recordCode ed) origin t 0x976 ∧
      gpr t = setReg (gpr s) 6 0x2d := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x976
    (mov_r32_imm32_effect_step 0x100000971 0xbe (by decide) 0x2d)
    (mov_r32_imm32_effect_exact 0x100000971 0xbe (by decide) 0x2d)
    h.rip rfl rfl rfl rfl (by rw [recordBase, recordLength]; decide)
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem at97b (h : Compiled.Cursor (recordCode ed) origin s 0x97b) :
    ∃ t, Compiled.Cursor (recordCode ed) origin t 0x97d ∧
      gpr t = gpr s ∧
      cond t 4 = (dword s 0 == 0) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x97d
    (test_r32_r32_effect_step 0x10000097b 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x10000097b 0xc0 (by decide))
    h.rip rfl rfl rfl rfl (by rw [recordBase, recordLength]; decide)
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have z : (CoreTransfer.status t).ZF = ((dword s 0 &&& dword s 0) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,z,BitVec.and_self]

theorem at97d [DataModel σ] (h : Compiled.Cursor (recordCode ed) origin s 0x97d) :
    ∃ t, Compiled.Cursor (recordCode ed) origin t (if cond s 4 then 0x9da else 0x97f) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := Compiled.exec h (if cond s 4 then 0x9da else 0x97f)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000097d) (jcc_rel8_effect_step 0x10000097d 4 0x5b) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000097d) (jcc_rel8_effect_exact 0x10000097d 4 0x5b) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl
    (by change (if cond s 4 then pcAt 0x9da else pcAt 0x97f) = _
        cases cond s 4 <;> rfl) (by rw [recordBase, recordLength]; decide)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem at97f [DataModel σ] (h : Compiled.Cursor (recordCode ed) origin s 0x97f)
    (read : DataReadable s (gpr s 3 + 0) 1) :
    ∃ t, Compiled.Cursor (recordCode ed) origin t 0x982 ∧
      gpr t = setReg (gpr s) 6 ((memLoad s.external (gpr s 3 + 0) 8).setWidth 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x982
    (movzx_r32_m8_effect_step_data 0x10000097f 6 (.base 3 .none) (by decide) (by decide) (by decide))
    (movzx_r32_m8_effect_exact_data 0x10000097f 6 (.base 3 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,read⟩ rfl rfl rfl rfl (by rw [recordBase, recordLength]; decide)
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem at982 (h : Compiled.Cursor (recordCode ed) origin s 0x982) :
    ∃ t, Compiled.Cursor (recordCode ed) origin t 0x985 ∧
      gpr t = setReg (gpr s) 7 (gpr s 12) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x985
    (mov_r64_r64_effect_step 0x100000982 0x4c 0xe7 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100000982 0x4c 0xe7 (by decide) (by decide))
    h.rip rfl rfl rfl rfl (by rw [recordBase, recordLength]; decide)
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem at98a (h : Compiled.Cursor (recordCode ed) origin s 0x98a) :
    ∃ t, Compiled.Cursor (recordCode ed) origin t 0x98c ∧
      gpr t = gpr s ∧
      cond t 4 = (dword s 0 == 0) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x98c
    (test_r32_r32_effect_step 0x10000098a 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x10000098a 0xc0 (by decide))
    h.rip rfl rfl rfl rfl (by rw [recordBase, recordLength]; decide)
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have z : (CoreTransfer.status t).ZF = ((dword s 0 &&& dword s 0) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,z,BitVec.and_self]

theorem at98c [DataModel σ] (h : Compiled.Cursor (recordCode ed) origin s 0x98c) :
    ∃ t, Compiled.Cursor (recordCode ed) origin t (if cond s 4 then 0x9da else 0x98e) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := Compiled.exec h (if cond s 4 then 0x9da else 0x98e)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000098c) (jcc_rel8_effect_step 0x10000098c 4 0x4c) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000098c) (jcc_rel8_effect_exact 0x10000098c 4 0x4c) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl
    (by change (if cond s 4 then pcAt 0x9da else pcAt 0x98e) = _
        cases cond s 4 <;> rfl) (by rw [recordBase, recordLength]; decide)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem at98e (h : Compiled.Cursor (recordCode ed) origin s 0x98e) :
    ∃ t, Compiled.Cursor (recordCode ed) origin t 0x995 ∧
      gpr t = setReg (gpr s) 7 (constantAt ed 0x1ad9) := by
  cases ed with
  | compact =>
      obtain ⟨t,go,e⟩ := Compiled.exec h 0x995
        (lea_r64_effect_step 0x10000098e 0x48 (by decide) 7 (.rip 0x1144) (by decide) (by decide) (by decide))
        (lea_r64_effect_exact 0x10000098e 0x48 (by decide) 7 (.rip 0x1144) (by decide) (by decide) (by decide))
        h.rip rfl rfl rfl rfl (by rw [recordBase, recordLength]; decide)
      refine ⟨t,go,?_⟩
      refine written (t := t) (s := s) (d := 7) e.writes ?_
      intro j ne
      exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl
  | extended =>
      obtain ⟨t,go,e⟩ := Compiled.exec h 0x995
        (lea_r64_effect_step 0x10000098e 0x48 (by decide) 7 (.rip 0x1334) (by decide) (by decide) (by decide))
        (lea_r64_effect_exact 0x10000098e 0x48 (by decide) 7 (.rip 0x1334) (by decide) (by decide) (by decide))
        h.rip rfl rfl rfl rfl (by rw [recordBase, recordLength]; decide)
      refine ⟨t,go,?_⟩
      refine written (t := t) (s := s) (d := 7) e.writes ?_
      intro j ne
      exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem at995 (h : Compiled.Cursor (recordCode ed) origin s 0x995) :
    ∃ t, Compiled.Cursor (recordCode ed) origin t 0x99a ∧
      gpr t = setReg (gpr s) 6 0xc := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x99a
    (mov_r32_imm32_effect_step 0x100000995 0xbe (by decide) 0xc)
    (mov_r32_imm32_effect_exact 0x100000995 0xbe (by decide) 0xc)
    h.rip rfl rfl rfl rfl (by rw [recordBase, recordLength]; decide)
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem at99f (h : Compiled.Cursor (recordCode ed) origin s 0x99f) :
    ∃ t, Compiled.Cursor (recordCode ed) origin t 0x9a1 ∧
      gpr t = gpr s ∧
      cond t 4 = (dword s 0 == 0) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x9a1
    (test_r32_r32_effect_step 0x10000099f 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x10000099f 0xc0 (by decide))
    h.rip rfl rfl rfl rfl (by rw [recordBase, recordLength]; decide)
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have z : (CoreTransfer.status t).ZF = ((dword s 0 &&& dword s 0) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,z,BitVec.and_self]

theorem at9a1 [DataModel σ] (h : Compiled.Cursor (recordCode ed) origin s 0x9a1) :
    ∃ t, Compiled.Cursor (recordCode ed) origin t (if cond s 4 then 0x9da else 0x9a3) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := Compiled.exec h (if cond s 4 then 0x9da else 0x9a3)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000009a1) (jcc_rel8_effect_step 0x1000009a1 4 0x37) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000009a1) (jcc_rel8_effect_exact 0x1000009a1 4 0x37) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl
    (by change (if cond s 4 then pcAt 0x9da else pcAt 0x9a3) = _
        cases cond s 4 <;> rfl) (by rw [recordBase, recordLength]; decide)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

end JobChannel.Controller
