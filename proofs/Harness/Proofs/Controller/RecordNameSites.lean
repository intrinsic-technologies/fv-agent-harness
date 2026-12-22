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

theorem at904 (h : Compiled.Cursor (recordCode ed) origin s 0x904) :
    ∃ t, Compiled.Cursor (recordCode ed) origin t 0x90b ∧
      gpr t = setReg (gpr s) 7 (constantAt ed 0x1b60) := by
  cases ed with
  | compact =>
      obtain ⟨t,go,e⟩ := Compiled.exec h 0x90b
        (lea_r64_effect_step 0x100000904 0x48 (by decide) 7 (.rip 0x1255) (by decide) (by decide) (by decide))
        (lea_r64_effect_exact 0x100000904 0x48 (by decide) 7 (.rip 0x1255) (by decide) (by decide) (by decide))
        h.rip rfl rfl rfl rfl (by rw [recordBase, recordLength]; decide)
      refine ⟨t,go,?_⟩
      refine written (t := t) (s := s) (d := 7) e.writes ?_
      intro j ne
      exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl
  | extended =>
      obtain ⟨t,go,e⟩ := Compiled.exec h 0x90b
        (lea_r64_effect_step 0x100000904 0x48 (by decide) 7 (.rip 0x1445) (by decide) (by decide) (by decide))
        (lea_r64_effect_exact 0x100000904 0x48 (by decide) 7 (.rip 0x1445) (by decide) (by decide) (by decide))
        h.rip rfl rfl rfl rfl (by rw [recordBase, recordLength]; decide)
      refine ⟨t,go,?_⟩
      refine written (t := t) (s := s) (d := 7) e.writes ?_
      intro j ne
      exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem at90b (h : Compiled.Cursor (recordCode ed) origin s 0x90b) :
    ∃ t, Compiled.Cursor (recordCode ed) origin t 0x910 ∧
      gpr t = setReg (gpr s) 6 0xa := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x910
    (mov_r32_imm32_effect_step 0x10000090b 0xbe (by decide) 0xa)
    (mov_r32_imm32_effect_exact 0x10000090b 0xbe (by decide) 0xa)
    h.rip rfl rfl rfl rfl (by rw [recordBase, recordLength]; decide)
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem at915 (h : Compiled.Cursor (recordCode ed) origin s 0x915) :
    ∃ t, Compiled.Cursor (recordCode ed) origin t 0x917 ∧
      gpr t = gpr s ∧
      cond t 4 = (dword s 0 == 0) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x917
    (test_r32_r32_effect_step 0x100000915 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x100000915 0xc0 (by decide))
    h.rip rfl rfl rfl rfl (by rw [recordBase, recordLength]; decide)
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have z : (CoreTransfer.status t).ZF = ((dword s 0 &&& dword s 0) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,z,BitVec.and_self]

theorem at917 [DataModel σ] (h : Compiled.Cursor (recordCode ed) origin s 0x917) :
    ∃ t, Compiled.Cursor (recordCode ed) origin t (if cond s 4 then 0x9da else 0x91d) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := Compiled.exec h (if cond s 4 then 0x9da else 0x91d)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000917) (jcc_rel32_effect_step 0x100000917 4 0xbd) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000917) (jcc_rel32_effect_exact 0x100000917 4 0xbd) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl
    (by change (if cond s 4 then pcAt 0x9da else pcAt 0x91d) = _
        cases cond s 4 <;> rfl) (by rw [recordBase, recordLength]; decide)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem at91d [DataModel σ] (h : Compiled.Cursor (recordCode ed) origin s 0x91d)
    (read : DataReadable s (gpr s 15 + 0) 4) :
    ∃ t, Compiled.Cursor (recordCode ed) origin t 0x920 ∧
      gpr t = setReg (gpr s) 0 ((memLoad s.external (gpr s 15 + 0) 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x920
    (mov_r32_m32_effect_step_data 0x10000091d 0x41 (by decide) 0 (.base 15 .none) (by decide) (by decide) (by decide))
    (mov_r32_m32_effect_exact_data 0x10000091d 0x41 (by decide) 0 (.base 15 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,read⟩ rfl rfl rfl rfl (by rw [recordBase, recordLength]; decide)
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem at920 (h : Compiled.Cursor (recordCode ed) origin s 0x920) :
    ∃ t, Compiled.Cursor (recordCode ed) origin t 0x924 ∧
      gpr t = setReg (gpr s) 0 (gpr s 0 + (gpr s 0 <<< 1) + 0) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x924
    (lea_r64_effect_step 0x100000920 0x48 (by decide) 0 (.sib 0 (some 0) 1 .none) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100000920 0x48 (by decide) 0 (.sib 0 (some 0) 1 .none) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl (by rw [recordBase, recordLength]; decide)
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem at924 (h : Compiled.Cursor (recordCode ed) origin s 0x924) :
    ∃ t, Compiled.Cursor (recordCode ed) origin t 0x92b ∧
      gpr t = setReg (gpr s) 1 (constantAt ed 0x1a70) := by
  cases ed with
  | compact =>
      obtain ⟨t,go,e⟩ := Compiled.exec h 0x92b
        (lea_r64_effect_step 0x100000924 0x48 (by decide) 1 (.rip 0x1145) (by decide) (by decide) (by decide))
        (lea_r64_effect_exact 0x100000924 0x48 (by decide) 1 (.rip 0x1145) (by decide) (by decide) (by decide))
        h.rip rfl rfl rfl rfl (by rw [recordBase, recordLength]; decide)
      refine ⟨t,go,?_⟩
      refine written (t := t) (s := s) (d := 1) e.writes ?_
      intro j ne
      exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl
  | extended =>
      obtain ⟨t,go,e⟩ := Compiled.exec h 0x92b
        (lea_r64_effect_step 0x100000924 0x48 (by decide) 1 (.rip 0x1335) (by decide) (by decide) (by decide))
        (lea_r64_effect_exact 0x100000924 0x48 (by decide) 1 (.rip 0x1335) (by decide) (by decide) (by decide))
        h.rip rfl rfl rfl rfl (by rw [recordBase, recordLength]; decide)
      refine ⟨t,go,?_⟩
      refine written (t := t) (s := s) (d := 1) e.writes ?_
      intro j ne
      exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem at92b (h : Compiled.Cursor (recordCode ed) origin s 0x92b) :
    ∃ t, Compiled.Cursor (recordCode ed) origin t 0x92f ∧
      gpr t = setReg (gpr s) 7 (gpr s 1 + (gpr s 0 <<< 2) + 0) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x92f
    (lea_r64_effect_step 0x10000092b 0x48 (by decide) 7 (.sib 1 (some 0) 2 .none) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x10000092b 0x48 (by decide) 7 (.sib 1 (some 0) 2 .none) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl (by rw [recordBase, recordLength]; decide)
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem at92f [DataModel σ] (h : Compiled.Cursor (recordCode ed) origin s 0x92f)
    (read : DataReadable s (gpr s 1 + (gpr s 0 <<< 2) + 11) 1) :
    ∃ t, Compiled.Cursor (recordCode ed) origin t 0x934 ∧
      gpr t = setReg (gpr s) 6 ((memLoad s.external (gpr s 1 + (gpr s 0 <<< 2) + 11) 8).setWidth 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x934
    (movzx_r32_m8_effect_step_data 0x10000092f 6 (.sib 1 (some 0) 2 (.d8 0xb)) (by decide) (by decide) (by decide))
    (movzx_r32_m8_effect_exact_data 0x10000092f 6 (.sib 1 (some 0) 2 (.d8 0xb)) (by decide) (by decide) (by decide))
    ⟨h.rip,read⟩ rfl rfl rfl rfl (by rw [recordBase, recordLength]; decide)
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem at939 (h : Compiled.Cursor (recordCode ed) origin s 0x939) :
    ∃ t, Compiled.Cursor (recordCode ed) origin t 0x93b ∧
      gpr t = gpr s ∧
      cond t 4 = (dword s 0 == 0) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x93b
    (test_r32_r32_effect_step 0x100000939 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x100000939 0xc0 (by decide))
    h.rip rfl rfl rfl rfl (by rw [recordBase, recordLength]; decide)
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have z : (CoreTransfer.status t).ZF = ((dword s 0 &&& dword s 0) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,z,BitVec.and_self]

theorem at93b [DataModel σ] (h : Compiled.Cursor (recordCode ed) origin s 0x93b) :
    ∃ t, Compiled.Cursor (recordCode ed) origin t (if cond s 4 then 0x9da else 0x941) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := Compiled.exec h (if cond s 4 then 0x9da else 0x941)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000093b) (jcc_rel32_effect_step 0x10000093b 4 0x99) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000093b) (jcc_rel32_effect_exact 0x10000093b 4 0x99) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl
    (by change (if cond s 4 then pcAt 0x9da else pcAt 0x941) = _
        cases cond s 4 <;> rfl) (by rw [recordBase, recordLength]; decide)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem at941 (h : Compiled.Cursor (recordCode ed) origin s 0x941) :
    ∃ t, Compiled.Cursor (recordCode ed) origin t 0x948 ∧
      gpr t = setReg (gpr s) 7 (constantAt ed 0x1ac4) := by
  cases ed with
  | compact =>
      obtain ⟨t,go,e⟩ := Compiled.exec h 0x948
        (lea_r64_effect_step 0x100000941 0x48 (by decide) 7 (.rip 0x117c) (by decide) (by decide) (by decide))
        (lea_r64_effect_exact 0x100000941 0x48 (by decide) 7 (.rip 0x117c) (by decide) (by decide) (by decide))
        h.rip rfl rfl rfl rfl (by rw [recordBase, recordLength]; decide)
      refine ⟨t,go,?_⟩
      refine written (t := t) (s := s) (d := 7) e.writes ?_
      intro j ne
      exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl
  | extended =>
      obtain ⟨t,go,e⟩ := Compiled.exec h 0x948
        (lea_r64_effect_step 0x100000941 0x48 (by decide) 7 (.rip 0x136c) (by decide) (by decide) (by decide))
        (lea_r64_effect_exact 0x100000941 0x48 (by decide) 7 (.rip 0x136c) (by decide) (by decide) (by decide))
        h.rip rfl rfl rfl rfl (by rw [recordBase, recordLength]; decide)
      refine ⟨t,go,?_⟩
      refine written (t := t) (s := s) (d := 7) e.writes ?_
      intro j ne
      exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem at948 (h : Compiled.Cursor (recordCode ed) origin s 0x948) :
    ∃ t, Compiled.Cursor (recordCode ed) origin t 0x94d ∧
      gpr t = setReg (gpr s) 6 0xf := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x94d
    (mov_r32_imm32_effect_step 0x100000948 0xbe (by decide) 0xf)
    (mov_r32_imm32_effect_exact 0x100000948 0xbe (by decide) 0xf)
    h.rip rfl rfl rfl rfl (by rw [recordBase, recordLength]; decide)
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

end JobChannel.Controller
