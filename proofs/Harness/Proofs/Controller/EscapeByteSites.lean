import Harness.Proofs.Controller.DriveCode
import X86Proofs.Instructions.And.Generated.Imm8.Triple
import X86Proofs.Instructions.Branch.Triple
import X86Proofs.Instructions.Cmp.Generated.Imm8.Triple
import X86Proofs.Instructions.Lea.Triple
import X86Proofs.Instructions.Mov.Triple
import X86Proofs.Instructions.Movzx.Generated.RM8.Triple
import X86Proofs.Instructions.NopMem.Triple
import X86Proofs.Instructions.Shr.Generated.R.Triple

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

theorem atbb0 [DataModel σ] (h : Compiled.Cursor (escapeCode ed) origin s 0xbb0)
    (read : DataReadable s (gpr s 3 + 0) 1) :
    ∃ t, Compiled.Cursor (escapeCode ed) origin t 0xbb3 ∧
      gpr t = setReg (gpr s) 0 ((memLoad s.external (gpr s 3 + 0) 8).setWidth 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0xbb3
    (movzx_r32_m8_effect_step_data 0x100000bb0 0 (.base 3 .none) (by decide) (by decide) (by decide))
    (movzx_r32_m8_effect_exact_data 0x100000bb0 0 (.base 3 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,read⟩ rfl rfl rfl rfl (by rw [escapeBase, escapeLength]; decide)
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem atbb3 (h : Compiled.Cursor (escapeCode ed) origin s 0xbb3) :
    ∃ t, Compiled.Cursor (escapeCode ed) origin t 0xbb6 ∧
      gpr t = gpr s ∧
      cond t 7 = !decide ((dword s 0).toNat ≤ 0x1f) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0xbb6
    (cmp_r32_imm8_effect_step 0x100000bb3 0xf8 0x1f (by decide) (by decide))
    (cmp_r32_imm8_effect_exact 0x100000bb3 0xf8 0x1f (by decide) (by decide))
    h.rip rfl rfl rfl rfl (by rw [escapeBase, escapeLength]; decide)
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 0) 0x1f := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_7,f,Refine.cmpSpec_CF,cmpSpec_ZF,Refine.toNat_lt_or_beq]
    rfl

theorem atbb6 [DataModel σ] (h : Compiled.Cursor (escapeCode ed) origin s 0xbb6) :
    ∃ t, Compiled.Cursor (escapeCode ed) origin t (if cond s 7 then 0xbf0 else 0xbb8) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := Compiled.exec h (if cond s 7 then 0xbf0 else 0xbb8)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000bb6) (jcc_rel8_effect_step 0x100000bb6 7 0x38) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000bb6) (jcc_rel8_effect_exact 0x100000bb6 7 0x38) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl
    (by change (if cond s 7 then pcAt 0xbf0 else pcAt 0xbb8) = _
        cases cond s 7 <;> rfl) (by rw [escapeBase, escapeLength]; decide)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem atbbf (h : Compiled.Cursor (escapeCode ed) origin s 0xbbf) :
    ∃ t, Compiled.Cursor (escapeCode ed) origin t 0xbc1 ∧
      gpr t = setReg (gpr s) 1 ((dword s 0).setWidth 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0xbc1
    (mov_r32_r32_effect_step 0x100000bbf 0xc1 (by decide))
    (mov_r32_r32_effect_exact 0x100000bbf 0xc1 (by decide))
    h.rip rfl rfl rfl rfl (by rw [escapeBase, escapeLength]; decide)
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem atbc1 (h : Compiled.Cursor (escapeCode ed) origin s 0xbc1) :
    ∃ t, Compiled.Cursor (escapeCode ed) origin t 0xbc4 ∧
      gpr t = setReg (gpr s) 1 ((dword s 1 >>> 4).setWidth 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0xbc4
    (shr_r32_imm8_effect_step 0x100000bc1 0xe9 0x4 (by decide) (by decide))
    (shr_r32_imm8_effect_exact 0x100000bc1 0xe9 0x4 (by decide) (by decide))
    h.rip rfl rfl rfl rfl (by rw [escapeBase, escapeLength]; decide)
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl

theorem atbc4 (h : Compiled.Cursor (escapeCode ed) origin s 0xbc4) :
    ∃ t, Compiled.Cursor (escapeCode ed) origin t 0xbcb ∧
      gpr t = setReg (gpr s) 2 (constantAt ed 0x1ba0) := by
  cases ed with
  | compact =>
      obtain ⟨t,go,e⟩ := Compiled.exec h 0xbcb
        (lea_r64_effect_step 0x100000bc4 0x48 (by decide) 2 (.rip 0xfd5) (by decide) (by decide) (by decide))
        (lea_r64_effect_exact 0x100000bc4 0x48 (by decide) 2 (.rip 0xfd5) (by decide) (by decide) (by decide))
        h.rip rfl rfl rfl rfl (by rw [escapeBase, escapeLength]; decide)
      refine ⟨t,go,?_⟩
      refine written (t := t) (s := s) (d := 2) e.writes ?_
      intro j ne
      exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl
  | extended =>
      obtain ⟨t,go,e⟩ := Compiled.exec h 0xbcb
        (lea_r64_effect_step 0x100000bc4 0x48 (by decide) 2 (.rip 0x11c5) (by decide) (by decide) (by decide))
        (lea_r64_effect_exact 0x100000bc4 0x48 (by decide) 2 (.rip 0x11c5) (by decide) (by decide) (by decide))
        h.rip rfl rfl rfl rfl (by rw [escapeBase, escapeLength]; decide)
      refine ⟨t,go,?_⟩
      refine written (t := t) (s := s) (d := 2) e.writes ?_
      intro j ne
      exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem atbcb [DataModel σ] (h : Compiled.Cursor (escapeCode ed) origin s 0xbcb)
    (read : DataReadable s (gpr s 1 + (gpr s 2 <<< 0) + 0) 1) :
    ∃ t, Compiled.Cursor (escapeCode ed) origin t 0xbcf ∧
      gpr t = setReg (gpr s) 1 ((memLoad s.external (gpr s 1 + (gpr s 2 <<< 0) + 0) 8).setWidth 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0xbcf
    (movzx_r32_m8_effect_step_data 0x100000bcb 1 (.sib 1 (some 2) 0 .none) (by decide) (by decide) (by decide))
    (movzx_r32_m8_effect_exact_data 0x100000bcb 1 (.sib 1 (some 2) 0 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,read⟩ rfl rfl rfl rfl (by rw [escapeBase, escapeLength]; decide)
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem atbd2 (h : Compiled.Cursor (escapeCode ed) origin s 0xbd2) :
    ∃ t, Compiled.Cursor (escapeCode ed) origin t 0xbd5 ∧
      gpr t = setReg (gpr s) 0 ((dword s 0 &&& 15).setWidth 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0xbd5
    (and_r32_imm8_effect_step 0x100000bd2 0xe0 0xf (by decide) (by decide))
    (and_r32_imm8_effect_exact 0x100000bd2 0xe0 0xf (by decide) (by decide))
    h.rip rfl rfl rfl rfl (by rw [escapeBase, escapeLength]; decide)
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem atbd5 [DataModel σ] (h : Compiled.Cursor (escapeCode ed) origin s 0xbd5)
    (read : DataReadable s (gpr s 0 + (gpr s 2 <<< 0) + 0) 1) :
    ∃ t, Compiled.Cursor (escapeCode ed) origin t 0xbd9 ∧
      gpr t = setReg (gpr s) 0 ((memLoad s.external (gpr s 0 + (gpr s 2 <<< 0) + 0) 8).setWidth 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0xbd9
    (movzx_r32_m8_effect_step_data 0x100000bd5 0 (.sib 0 (some 2) 0 .none) (by decide) (by decide) (by decide))
    (movzx_r32_m8_effect_exact_data 0x100000bd5 0 (.sib 0 (some 2) 0 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,read⟩ rfl rfl rfl rfl (by rw [escapeBase, escapeLength]; decide)
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem atbdc (h : Compiled.Cursor (escapeCode ed) origin s 0xbdc) :
    ∃ t, Compiled.Cursor (escapeCode ed) origin t 0xbe0 ∧
      gpr t = setReg (gpr s) 7 (gpr s 5 + (-46#64)) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0xbe0
    (lea_r64_effect_step 0x100000bdc 0x48 (by decide) 7 (.base 5 (.d8 0xd2)) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100000bdc 0x48 (by decide) 7 (.base 5 (.d8 0xd2)) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl (by rw [escapeBase, escapeLength]; decide)
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem atbe0 (h : Compiled.Cursor (escapeCode ed) origin s 0xbe0) :
    ∃ t, Compiled.Cursor (escapeCode ed) origin t 0xbe5 ∧
      gpr t = setReg (gpr s) 6 0x6 := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0xbe5
    (mov_r32_imm32_effect_step 0x100000be0 0xbe (by decide) 0x6)
    (mov_r32_imm32_effect_exact 0x100000be0 0xbe (by decide) 0x6)
    h.rip rfl rfl rfl rfl (by rw [escapeBase, escapeLength]; decide)
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem atbe5 [DataModel σ] [StackModel σ] (h : Compiled.Cursor (escapeCode ed) origin s 0xbe5) :
    ∃ t, Compiled.Cursor (escapeCode ed) origin t 0xc17 ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0xc17
    (jmp_rel8_effect_step_data 0x100000be5 0x30 (Nat.lt_of_lt_of_le (by decide) h.wide))
    (jmp_rel8_effect_exact_data 0x100000be5 0x30 (Nat.lt_of_lt_of_le (by decide) h.wide))
    h.rip rfl rfl rfl rfl (by rw [escapeBase, escapeLength]; decide)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

end JobChannel.Controller
