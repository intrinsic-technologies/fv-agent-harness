import Harness.Proofs.Controller.DriveCode
import X86Proofs.Instructions.Branch.Triple
import X86Proofs.Instructions.Mov.Triple
import X86Proofs.Instructions.Neg.Generated.R.Triple
import X86Proofs.Instructions.NopMem.Triple
import X86Proofs.Instructions.Setcc.Generated.R8.Triple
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

theorem atb81 (h : Compiled.Cursor (escapeCode ed) origin s 0xb81) :
    ∃ t, Compiled.Cursor (escapeCode ed) origin t 0xb84 ∧
      gpr t = setReg (gpr s) 5 (gpr s 4) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0xb84
    (mov_r64_r64_effect_step 0x100000b81 0x48 0xe5 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100000b81 0x48 0xe5 (by decide) (by decide))
    h.rip rfl rfl rfl rfl (by rw [escapeBase, escapeLength]; decide)
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 5) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 5,.rip]; simp; exact ne) rfl

theorem atb8e (h : Compiled.Cursor (escapeCode ed) origin s 0xb8e) :
    ∃ t, Compiled.Cursor (escapeCode ed) origin t 0xb90 ∧
      gpr t = gpr s ∧
      cond t 4 = (dword s 6 == 0) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0xb90
    (test_r32_r32_effect_step 0x100000b8e 0xf6 (by decide))
    (test_r32_r32_effect_exact 0x100000b8e 0xf6 (by decide))
    h.rip rfl rfl rfl rfl (by rw [escapeBase, escapeLength]; decide)
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have z : (CoreTransfer.status t).ZF = ((dword s 6 &&& dword s 6) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,z,BitVec.and_self]

theorem atb90 (h : Compiled.Cursor (escapeCode ed) origin s 0xb90) :
    ∃ t, Compiled.Cursor (escapeCode ed) origin t 0xb94 ∧
      gpr t = setReg (gpr s) 12 (mergeGPR 8 (if cond s 4 then 1 else 0) (gpr s 12)) ∧
      cond t 4 = cond s 4 := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0xb94
    (X86Proofs.Lift.StepEffect.atFlags fun c => (setcc_r8_rex_effect_step 0x100000b90 4 0x41 (by decide) 0xc4 (by decide) c))
    (X86Proofs.Lift.StepExact.atFlags fun c => (setcc_r8_rex_effect_exact 0x100000b90 4 0x41 (by decide) 0xc4 (by decide) c))
    h.rip rfl rfl rfl rfl (by rw [escapeBase, escapeLength]; decide)
  refine ⟨t,go,?_,?_⟩
  · refine written (t := t) (s := s) (d := 12) e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 12,.rip]; simp; exact ne) rfl
  · have f : CoreTransfer.status t = CoreTransfer.status s :=
      e.agrees.agree .flags (by change _ ∉ [Component.reg 12,.rip]; decide) rfl
    rw [CoreTransfer.cond,CoreTransfer.cond,f]

theorem atb94 [DataModel σ] (h : Compiled.Cursor (escapeCode ed) origin s 0xb94) :
    ∃ t, Compiled.Cursor (escapeCode ed) origin t (if cond s 4 then 0xc3e else 0xb9a) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := Compiled.exec h (if cond s 4 then 0xc3e else 0xb9a)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000b94) (jcc_rel32_effect_step 0x100000b94 4 0xa4) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000b94) (jcc_rel32_effect_exact 0x100000b94 4 0xa4) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl
    (by change (if cond s 4 then pcAt 0xc3e else pcAt 0xb9a) = _
        cases cond s 4 <;> rfl) (by rw [escapeBase, escapeLength]; decide)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem atb9a (h : Compiled.Cursor (escapeCode ed) origin s 0xb9a) :
    ∃ t, Compiled.Cursor (escapeCode ed) origin t 0xb9d ∧
      gpr t = setReg (gpr s) 3 (gpr s 7) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0xb9d
    (mov_r64_r64_effect_step 0x100000b9a 0x48 0xfb (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100000b9a 0x48 0xfb (by decide) (by decide))
    h.rip rfl rfl rfl rfl (by rw [escapeBase, escapeLength]; decide)
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 3) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 3,.rip]; simp; exact ne) rfl

theorem atb9d (h : Compiled.Cursor (escapeCode ed) origin s 0xb9d) :
    ∃ t, Compiled.Cursor (escapeCode ed) origin t 0xba0 ∧
      gpr t = setReg (gpr s) 15 ((dword s 6).setWidth 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0xba0
    (mov_r32_r32_rex_effect_step 0x100000b9d 0x41 0xf7 (by decide) (by decide))
    (mov_r32_r32_rex_effect_exact 0x100000b9d 0x41 0xf7 (by decide) (by decide))
    h.rip rfl rfl rfl rfl (by rw [escapeBase, escapeLength]; decide)
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 15) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 15,.rip]; simp; exact ne) rfl

theorem atba0 (h : Compiled.Cursor (escapeCode ed) origin s 0xba0) :
    ∃ t, Compiled.Cursor (escapeCode ed) origin t 0xba3 ∧
      gpr t = setReg (gpr s) 13 (gpr s 15) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0xba3
    (mov_r64_r64_effect_step 0x100000ba0 0x4d 0xfd (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100000ba0 0x4d 0xfd (by decide) (by decide))
    h.rip rfl rfl rfl rfl (by rw [escapeBase, escapeLength]; decide)
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 13) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 13,.rip]; simp; exact ne) rfl

theorem atba3 (h : Compiled.Cursor (escapeCode ed) origin s 0xba3) :
    ∃ t, Compiled.Cursor (escapeCode ed) origin t 0xba6 ∧
      gpr t = setReg (gpr s) 13 (-gpr s 13) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0xba6
    (neg_r64_effect_step 0x100000ba3 0x49 0xdd (by decide) (by decide) (by decide))
    (neg_r64_effect_exact 0x100000ba3 0x49 0xdd (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl (by rw [escapeBase, escapeLength]; decide)
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 13) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 13,.flags,.rip]; simp; exact ne) rfl

theorem atba6 (h : Compiled.Cursor (escapeCode ed) origin s 0xba6) :
    ∃ t, Compiled.Cursor (escapeCode ed) origin t 0xbac ∧
      gpr t = setReg (gpr s) 14 0x1 := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0xbac
    (mov_r32_imm32_rex_effect_step 0x100000ba6 0x41 0xbe (by decide) (by decide) 0x1)
    (mov_r32_imm32_rex_effect_exact 0x100000ba6 0x41 0xbe (by decide) (by decide) 0x1)
    h.rip rfl rfl rfl rfl (by rw [escapeBase, escapeLength]; decide)
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 14) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 14,.rip]; simp; exact ne) rfl

theorem atbac (h : Compiled.Cursor (escapeCode ed) origin s 0xbac) :
    ∃ t, Compiled.Cursor (escapeCode ed) origin t 0xbb0 ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0xbb0
    (nop_m_effect_step 0x100000bac [] (by decide) (by decide) (.base 0 (.d8 0x0)) (by decide) (by decide) (by decide))
    (nop_m_effect_exact 0x100000bac [] (by decide) (by decide) (.base 0 (.d8 0x0)) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl (by rw [escapeBase, escapeLength]; decide)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

end JobChannel.Controller
