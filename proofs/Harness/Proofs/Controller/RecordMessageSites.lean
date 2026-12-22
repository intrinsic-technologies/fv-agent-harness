import Harness.Proofs.Controller.DriveCode
import X86Proofs.Instructions.Add.Generated.Imm8.Triple
import X86Proofs.Instructions.Branch.Triple
import X86Proofs.Instructions.Lea.Triple
import X86Proofs.Instructions.Mov.Triple
import X86Proofs.Instructions.MovLoad.Triple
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

theorem at863 (h : Compiled.Cursor (recordCode ed) origin s 0x863) :
    ∃ t, Compiled.Cursor (recordCode ed) origin t 0x86a ∧
      gpr t = setReg (gpr s) 7 (constantAt ed 0x1ae6) := by
  cases ed with
  | compact =>
      obtain ⟨t,go,e⟩ := Compiled.exec h 0x86a
        (lea_r64_effect_step 0x100000863 0x48 (by decide) 7 (.rip 0x127c) (by decide) (by decide) (by decide))
        (lea_r64_effect_exact 0x100000863 0x48 (by decide) 7 (.rip 0x127c) (by decide) (by decide) (by decide))
        h.rip rfl rfl rfl rfl (by rw [recordBase, recordLength]; decide)
      refine ⟨t,go,?_⟩
      refine written (t := t) (s := s) (d := 7) e.writes ?_
      intro j ne
      exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl
  | extended =>
      obtain ⟨t,go,e⟩ := Compiled.exec h 0x86a
        (lea_r64_effect_step 0x100000863 0x48 (by decide) 7 (.rip 0x146c) (by decide) (by decide) (by decide))
        (lea_r64_effect_exact 0x100000863 0x48 (by decide) 7 (.rip 0x146c) (by decide) (by decide) (by decide))
        h.rip rfl rfl rfl rfl (by rw [recordBase, recordLength]; decide)
      refine ⟨t,go,?_⟩
      refine written (t := t) (s := s) (d := 7) e.writes ?_
      intro j ne
      exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem at86a (h : Compiled.Cursor (recordCode ed) origin s 0x86a) :
    ∃ t, Compiled.Cursor (recordCode ed) origin t 0x86f ∧
      gpr t = setReg (gpr s) 6 0x4f := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x86f
    (mov_r32_imm32_effect_step 0x10000086a 0xbe (by decide) 0x4f)
    (mov_r32_imm32_effect_exact 0x10000086a 0xbe (by decide) 0x4f)
    h.rip rfl rfl rfl rfl (by rw [recordBase, recordLength]; decide)
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem at874 (h : Compiled.Cursor (recordCode ed) origin s 0x874) :
    ∃ t, Compiled.Cursor (recordCode ed) origin t 0x876 ∧
      gpr t = gpr s ∧
      cond t 4 = (dword s 0 == 0) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x876
    (test_r32_r32_effect_step 0x100000874 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x100000874 0xc0 (by decide))
    h.rip rfl rfl rfl rfl (by rw [recordBase, recordLength]; decide)
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have z : (CoreTransfer.status t).ZF = ((dword s 0 &&& dword s 0) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,z,BitVec.and_self]

theorem at876 [DataModel σ] (h : Compiled.Cursor (recordCode ed) origin s 0x876) :
    ∃ t, Compiled.Cursor (recordCode ed) origin t (if cond s 4 then 0x9da else 0x87c) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := Compiled.exec h (if cond s 4 then 0x9da else 0x87c)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000876) (jcc_rel32_effect_step 0x100000876 4 0x15e) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000876) (jcc_rel32_effect_exact 0x100000876 4 0x15e) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl
    (by change (if cond s 4 then pcAt 0x9da else pcAt 0x87c) = _
        cases cond s 4 <;> rfl) (by rw [recordBase, recordLength]; decide)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem at87c [DataModel σ] (h : Compiled.Cursor (recordCode ed) origin s 0x87c)
    (read : DataReadable s (gpr s 15 + 12) 4) :
    ∃ t, Compiled.Cursor (recordCode ed) origin t 0x880 ∧
      gpr t = setReg (gpr s) 6 ((memLoad s.external (gpr s 15 + 12) 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x880
    (mov_r32_m32_effect_step_data 0x10000087c 0x41 (by decide) 6 (.base 15 (.d8 0xc)) (by decide) (by decide) (by decide))
    (mov_r32_m32_effect_exact_data 0x10000087c 0x41 (by decide) 6 (.base 15 (.d8 0xc)) (by decide) (by decide) (by decide))
    ⟨h.rip,read⟩ rfl rfl rfl rfl (by rw [recordBase, recordLength]; decide)
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem at880 (h : Compiled.Cursor (recordCode ed) origin s 0x880) :
    ∃ t, Compiled.Cursor (recordCode ed) origin t 0x883 ∧
      gpr t = setReg (gpr s) 7 (gpr s 14) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x883
    (mov_r64_r64_effect_step 0x100000880 0x4c 0xf7 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100000880 0x4c 0xf7 (by decide) (by decide))
    h.rip rfl rfl rfl rfl (by rw [recordBase, recordLength]; decide)
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem at888 (h : Compiled.Cursor (recordCode ed) origin s 0x888) :
    ∃ t, Compiled.Cursor (recordCode ed) origin t 0x88a ∧
      gpr t = gpr s ∧
      cond t 4 = (dword s 0 == 0) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x88a
    (test_r32_r32_effect_step 0x100000888 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x100000888 0xc0 (by decide))
    h.rip rfl rfl rfl rfl (by rw [recordBase, recordLength]; decide)
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have z : (CoreTransfer.status t).ZF = ((dword s 0 &&& dword s 0) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,z,BitVec.and_self]

theorem at88a [DataModel σ] (h : Compiled.Cursor (recordCode ed) origin s 0x88a) :
    ∃ t, Compiled.Cursor (recordCode ed) origin t (if cond s 4 then 0x9da else 0x890) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := Compiled.exec h (if cond s 4 then 0x9da else 0x890)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000088a) (jcc_rel32_effect_step 0x10000088a 4 0x14a) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000088a) (jcc_rel32_effect_exact 0x10000088a 4 0x14a) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl
    (by change (if cond s 4 then pcAt 0x9da else pcAt 0x890) = _
        cases cond s 4 <;> rfl) (by rw [recordBase, recordLength]; decide)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem at890 (h : Compiled.Cursor (recordCode ed) origin s 0x890) :
    ∃ t, Compiled.Cursor (recordCode ed) origin t 0x897 ∧
      gpr t = setReg (gpr s) 7 (constantAt ed 0x1b36) := by
  cases ed with
  | compact =>
      obtain ⟨t,go,e⟩ := Compiled.exec h 0x897
        (lea_r64_effect_step 0x100000890 0x48 (by decide) 7 (.rip 0x129f) (by decide) (by decide) (by decide))
        (lea_r64_effect_exact 0x100000890 0x48 (by decide) 7 (.rip 0x129f) (by decide) (by decide) (by decide))
        h.rip rfl rfl rfl rfl (by rw [recordBase, recordLength]; decide)
      refine ⟨t,go,?_⟩
      refine written (t := t) (s := s) (d := 7) e.writes ?_
      intro j ne
      exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl
  | extended =>
      obtain ⟨t,go,e⟩ := Compiled.exec h 0x897
        (lea_r64_effect_step 0x100000890 0x48 (by decide) 7 (.rip 0x148f) (by decide) (by decide) (by decide))
        (lea_r64_effect_exact 0x100000890 0x48 (by decide) 7 (.rip 0x148f) (by decide) (by decide) (by decide))
        h.rip rfl rfl rfl rfl (by rw [recordBase, recordLength]; decide)
      refine ⟨t,go,?_⟩
      refine written (t := t) (s := s) (d := 7) e.writes ?_
      intro j ne
      exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem at897 (h : Compiled.Cursor (recordCode ed) origin s 0x897) :
    ∃ t, Compiled.Cursor (recordCode ed) origin t 0x89c ∧
      gpr t = setReg (gpr s) 6 0x4 := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x89c
    (mov_r32_imm32_effect_step 0x100000897 0xbe (by decide) 0x4)
    (mov_r32_imm32_effect_exact 0x100000897 0xbe (by decide) 0x4)
    h.rip rfl rfl rfl rfl (by rw [recordBase, recordLength]; decide)
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem at89c (h : Compiled.Cursor (recordCode ed) origin s 0x89c) :
    ∃ t, Compiled.Cursor (recordCode ed) origin t 0x8a0 ∧
      gpr t = setReg (gpr s) 4 (gpr s 4 + 8) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x8a0
    (add_r64_imm8_effect_step 0x10000089c 0x48 0xc4 0x8 (by decide) (by decide) (by decide))
    (add_r64_imm8_effect_exact 0x10000089c 0x48 0xc4 0x8 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl (by rw [recordBase, recordLength]; decide)
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 4) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 4,.flags,.rip]; simp; exact ne) rfl

theorem at8aa [DataModel σ] [StackModel σ] (h : Compiled.Cursor (recordCode ed) origin s 0x8aa) :
    ∃ t, Compiled.Cursor (recordCode ed) origin t 0x460 ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x460
    (jmp_rel32_effect_step_data 0x1000008aa 0xfffffbb1 (Nat.lt_of_lt_of_le (by decide) h.wide))
    (jmp_rel32_effect_exact_data 0x1000008aa 0xfffffbb1 (Nat.lt_of_lt_of_le (by decide) h.wide))
    h.rip rfl rfl rfl rfl (by rw [recordBase, recordLength]; decide)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

end JobChannel.Controller
