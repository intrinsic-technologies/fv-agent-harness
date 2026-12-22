import Harness.Proofs.Controller.DriveCode
import X86Proofs.Instructions.Branch.Triple
import X86Proofs.Instructions.Cmp.Generated.Imm8.Triple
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

variable {origin : X86.State σ} {ed : Edition}

theorem atbf0 (h : Compiled.Cursor (escapeCode ed) origin s 0xbf0) :
    ∃ t, Compiled.Cursor (escapeCode ed) origin t 0xbf3 ∧
      gpr t = gpr s ∧
      cond t 4 = ((dword s 0) == 0x5c) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0xbf3
    (cmp_r32_imm8_effect_step 0x100000bf0 0xf8 0x5c (by decide) (by decide))
    (cmp_r32_imm8_effect_exact 0x100000bf0 0xf8 0x5c (by decide) (by decide))
    h.rip rfl rfl rfl rfl (by rw [escapeBase, escapeLength]; decide)
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 0) 0x5c := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF]

theorem atbf3 [DataModel σ] (h : Compiled.Cursor (escapeCode ed) origin s 0xbf3) :
    ∃ t, Compiled.Cursor (escapeCode ed) origin t (if cond s 4 then 0xbfa else 0xbf5) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := Compiled.exec h (if cond s 4 then 0xbfa else 0xbf5)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000bf3) (jcc_rel8_effect_step 0x100000bf3 4 0x5) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000bf3) (jcc_rel8_effect_exact 0x100000bf3 4 0x5) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl
    (by change (if cond s 4 then pcAt 0xbfa else pcAt 0xbf5) = _
        cases cond s 4 <;> rfl) (by rw [escapeBase, escapeLength]; decide)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem atbf5 (h : Compiled.Cursor (escapeCode ed) origin s 0xbf5) :
    ∃ t, Compiled.Cursor (escapeCode ed) origin t 0xbf8 ∧
      gpr t = gpr s ∧
      cond t 5 = !((dword s 0) == 0x22) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0xbf8
    (cmp_r32_imm8_effect_step 0x100000bf5 0xf8 0x22 (by decide) (by decide))
    (cmp_r32_imm8_effect_exact 0x100000bf5 0xf8 0x22 (by decide) (by decide))
    h.rip rfl rfl rfl rfl (by rw [escapeBase, escapeLength]; decide)
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 0) 0x22 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

theorem atbf8 [DataModel σ] (h : Compiled.Cursor (escapeCode ed) origin s 0xbf8) :
    ∃ t, Compiled.Cursor (escapeCode ed) origin t (if cond s 5 then 0xc0f else 0xbfa) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := Compiled.exec h (if cond s 5 then 0xc0f else 0xbfa)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000bf8) (jcc_rel8_effect_step 0x100000bf8 5 0x15) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000bf8) (jcc_rel8_effect_exact 0x100000bf8 5 0x15) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl
    (by change (if cond s 5 then pcAt 0xc0f else pcAt 0xbfa) = _
        cases cond s 5 <;> rfl) (by rw [escapeBase, escapeLength]; decide)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem atbfa (h : Compiled.Cursor (escapeCode ed) origin s 0xbfa) :
    ∃ t, Compiled.Cursor (escapeCode ed) origin t 0xc01 ∧
      gpr t = setReg (gpr s) 7 (constantAt ed 0x1ad7) := by
  cases ed with
  | compact =>
      obtain ⟨t,go,e⟩ := Compiled.exec h 0xc01
        (lea_r64_effect_step 0x100000bfa 0x48 (by decide) 7 (.rip 0xed6) (by decide) (by decide) (by decide))
        (lea_r64_effect_exact 0x100000bfa 0x48 (by decide) 7 (.rip 0xed6) (by decide) (by decide) (by decide))
        h.rip rfl rfl rfl rfl (by rw [escapeBase, escapeLength]; decide)
      refine ⟨t,go,?_⟩
      refine written (t := t) (s := s) (d := 7) e.writes ?_
      intro j ne
      exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl
  | extended =>
      obtain ⟨t,go,e⟩ := Compiled.exec h 0xc01
        (lea_r64_effect_step 0x100000bfa 0x48 (by decide) 7 (.rip 0x10c6) (by decide) (by decide) (by decide))
        (lea_r64_effect_exact 0x100000bfa 0x48 (by decide) 7 (.rip 0x10c6) (by decide) (by decide) (by decide))
        h.rip rfl rfl rfl rfl (by rw [escapeBase, escapeLength]; decide)
      refine ⟨t,go,?_⟩
      refine written (t := t) (s := s) (d := 7) e.writes ?_
      intro j ne
      exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem atc01 (h : Compiled.Cursor (escapeCode ed) origin s 0xc01) :
    ∃ t, Compiled.Cursor (escapeCode ed) origin t 0xc06 ∧
      gpr t = setReg (gpr s) 6 0x1 := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0xc06
    (mov_r32_imm32_effect_step 0x100000c01 0xbe (by decide) 0x1)
    (mov_r32_imm32_effect_exact 0x100000c01 0xbe (by decide) 0x1)
    h.rip rfl rfl rfl rfl (by rw [escapeBase, escapeLength]; decide)
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem atc0b (h : Compiled.Cursor (escapeCode ed) origin s 0xc0b) :
    ∃ t, Compiled.Cursor (escapeCode ed) origin t 0xc0d ∧
      gpr t = gpr s ∧
      cond t 4 = (dword s 0 == 0) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0xc0d
    (test_r32_r32_effect_step 0x100000c0b 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x100000c0b 0xc0 (by decide))
    h.rip rfl rfl rfl rfl (by rw [escapeBase, escapeLength]; decide)
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have z : (CoreTransfer.status t).ZF = ((dword s 0 &&& dword s 0) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,z,BitVec.and_self]

theorem atc0d [DataModel σ] (h : Compiled.Cursor (escapeCode ed) origin s 0xc0d) :
    ∃ t, Compiled.Cursor (escapeCode ed) origin t (if cond s 4 then 0xc3e else 0xc0f) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := Compiled.exec h (if cond s 4 then 0xc3e else 0xc0f)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000c0d) (jcc_rel8_effect_step 0x100000c0d 4 0x2f) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000c0d) (jcc_rel8_effect_exact 0x100000c0d 4 0x2f) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl
    (by change (if cond s 4 then pcAt 0xc3e else pcAt 0xc0f) = _
        cases cond s 4 <;> rfl) (by rw [escapeBase, escapeLength]; decide)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem atc0f (h : Compiled.Cursor (escapeCode ed) origin s 0xc0f) :
    ∃ t, Compiled.Cursor (escapeCode ed) origin t 0xc12 ∧
      gpr t = setReg (gpr s) 7 (gpr s 3) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0xc12
    (mov_r64_r64_effect_step 0x100000c0f 0x48 0xdf (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100000c0f 0x48 0xdf (by decide) (by decide))
    h.rip rfl rfl rfl rfl (by rw [escapeBase, escapeLength]; decide)
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem atc12 (h : Compiled.Cursor (escapeCode ed) origin s 0xc12) :
    ∃ t, Compiled.Cursor (escapeCode ed) origin t 0xc17 ∧
      gpr t = setReg (gpr s) 6 0x1 := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0xc17
    (mov_r32_imm32_effect_step 0x100000c12 0xbe (by decide) 0x1)
    (mov_r32_imm32_effect_exact 0x100000c12 0xbe (by decide) 0x1)
    h.rip rfl rfl rfl rfl (by rw [escapeBase, escapeLength]; decide)
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem atc1c (h : Compiled.Cursor (escapeCode ed) origin s 0xc1c) :
    ∃ t, Compiled.Cursor (escapeCode ed) origin t 0xc1e ∧
      gpr t = gpr s ∧
      cond t 4 = (dword s 0 == 0) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0xc1e
    (test_r32_r32_effect_step 0x100000c1c 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x100000c1c 0xc0 (by decide))
    h.rip rfl rfl rfl rfl (by rw [escapeBase, escapeLength]; decide)
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have z : (CoreTransfer.status t).ZF = ((dword s 0 &&& dword s 0) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,z,BitVec.and_self]

theorem atc1e [DataModel σ] (h : Compiled.Cursor (escapeCode ed) origin s 0xc1e) :
    ∃ t, Compiled.Cursor (escapeCode ed) origin t (if cond s 4 then 0xc3e else 0xc20) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := Compiled.exec h (if cond s 4 then 0xc3e else 0xc20)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000c1e) (jcc_rel8_effect_step 0x100000c1e 4 0x1e) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000c1e) (jcc_rel8_effect_exact 0x100000c1e 4 0x1e) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl
    (by change (if cond s 4 then pcAt 0xc3e else pcAt 0xc20) = _
        cases cond s 4 <;> rfl) (by rw [escapeBase, escapeLength]; decide)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

end JobChannel.Controller
