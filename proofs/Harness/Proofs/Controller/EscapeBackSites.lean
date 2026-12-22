import Harness.Proofs.Controller.DriveCode
import X86Proofs.Instructions.Add.Generated.Imm8.Triple
import X86Proofs.Instructions.And.Generated.Imm8.Triple
import X86Proofs.Instructions.Branch.Triple
import X86Proofs.Instructions.Cmp.Generated.Imm8.Triple
import X86Proofs.Instructions.Cmp.Generated.RR.Triple
import X86Proofs.Instructions.Inc.Generated.R.Triple
import X86Proofs.Instructions.Lea.Triple
import X86Proofs.Instructions.Movzx.Generated.RR8.Triple
import X86Proofs.Instructions.Setcc.Generated.R8.Triple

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

theorem atc20 (h : Compiled.Cursor (escapeCode ed) origin s 0xc20) :
    ∃ t, Compiled.Cursor (escapeCode ed) origin t 0xc23 ∧
      gpr t = gpr s ∧
      cond t 3 = !decide ((gpr s 14).toNat < (gpr s 15).toNat) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0xc23
    (cmp_r64_r64_effect_step 0x100000c20 0x4d 0xfe (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x100000c20 0x4d 0xfe (by decide) (by decide))
    h.rip rfl rfl rfl rfl (by rw [escapeBase, escapeLength]; decide)
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (gpr s 14) (gpr s 15) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_3,f,Refine.cmpSpec_CF]

theorem atc23 (h : Compiled.Cursor (escapeCode ed) origin s 0xc23) :
    ∃ t, Compiled.Cursor (escapeCode ed) origin t 0xc27 ∧
      gpr t = setReg (gpr s) 12 (mergeGPR 8 (if cond s 3 then 1 else 0) (gpr s 12)) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0xc27
    (X86Proofs.Lift.StepEffect.atFlags fun c => (setcc_r8_rex_effect_step 0x100000c23 3 0x41 (by decide) 0xc4 (by decide) c))
    (X86Proofs.Lift.StepExact.atFlags fun c => (setcc_r8_rex_effect_exact 0x100000c23 3 0x41 (by decide) 0xc4 (by decide) c))
    h.rip rfl rfl rfl rfl (by rw [escapeBase, escapeLength]; decide)
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 12) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 12,.rip]; simp; exact ne) rfl

theorem atc27 (h : Compiled.Cursor (escapeCode ed) origin s 0xc27) :
    ∃ t, Compiled.Cursor (escapeCode ed) origin t 0xc2a ∧
      gpr t = setReg (gpr s) 3 (gpr s 3 + 1) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0xc2a
    (inc_r64_effect_step 0x100000c27 0x48 0xc3 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x100000c27 0x48 0xc3 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl (by rw [escapeBase, escapeLength]; decide)
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 3) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 3,.flags,.rip]; simp; exact ne) rfl

theorem atc2a (h : Compiled.Cursor (escapeCode ed) origin s 0xc2a) :
    ∃ t, Compiled.Cursor (escapeCode ed) origin t 0xc2e ∧
      gpr t = setReg (gpr s) 0 (gpr s 14 + (gpr s 13 <<< 0) + 0) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0xc2e
    (lea_r64_effect_step 0x100000c2a 0x4b (by decide) 0 (.sib 14 (some 13) 0 .none) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100000c2a 0x4b (by decide) 0 (.sib 14 (some 13) 0 .none) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl (by rw [escapeBase, escapeLength]; decide)
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem atc2e (h : Compiled.Cursor (escapeCode ed) origin s 0xc2e) :
    ∃ t, Compiled.Cursor (escapeCode ed) origin t 0xc31 ∧
      gpr t = setReg (gpr s) 0 (gpr s 0 + 1) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0xc31
    (inc_r64_effect_step 0x100000c2e 0x48 0xc0 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x100000c2e 0x48 0xc0 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl (by rw [escapeBase, escapeLength]; decide)
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem atc31 (h : Compiled.Cursor (escapeCode ed) origin s 0xc31) :
    ∃ t, Compiled.Cursor (escapeCode ed) origin t 0xc34 ∧
      gpr t = setReg (gpr s) 14 (gpr s 14 + 1) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0xc34
    (inc_r64_effect_step 0x100000c31 0x49 0xc6 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x100000c31 0x49 0xc6 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl (by rw [escapeBase, escapeLength]; decide)
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 14) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 14,.flags,.rip]; simp; exact ne) rfl

theorem atc34 (h : Compiled.Cursor (escapeCode ed) origin s 0xc34) :
    ∃ t, Compiled.Cursor (escapeCode ed) origin t 0xc38 ∧
      gpr t = gpr s ∧
      cond t 5 = !((gpr s 0) == 0x1) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0xc38
    (cmp_r64_imm8_effect_step 0x100000c34 0x48 0xf8 0x1 (by decide) (by decide) (by decide))
    (cmp_r64_imm8_effect_exact 0x100000c34 0x48 0xf8 0x1 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl (by rw [escapeBase, escapeLength]; decide)
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (gpr s 0) 0x1 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

theorem atc38 [DataModel σ] (h : Compiled.Cursor (escapeCode ed) origin s 0xc38) :
    ∃ t, Compiled.Cursor (escapeCode ed) origin t (if cond s 5 then 0xbb0 else 0xc3e) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := Compiled.exec h (if cond s 5 then 0xbb0 else 0xc3e)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000c38) (jcc_rel32_effect_step 0x100000c38 5 0xffffff72) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000c38) (jcc_rel32_effect_exact 0x100000c38 5 0xffffff72) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl
    (by change (if cond s 5 then pcAt 0xbb0 else pcAt 0xc3e) = _
        cases cond s 5 <;> rfl) (by rw [escapeBase, escapeLength]; decide)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem atc3e (h : Compiled.Cursor (escapeCode ed) origin s 0xc3e) :
    ∃ t, Compiled.Cursor (escapeCode ed) origin t 0xc42 ∧
      gpr t = setReg (gpr s) 0 ((octet s 12).setWidth 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0xc42
    (movzx_r32_r8_rex_effect_step 0x100000c3e 0x41 (by decide) 0xc4 (by decide))
    (movzx_r32_r8_rex_effect_exact 0x100000c3e 0x41 (by decide) 0xc4 (by decide))
    h.rip rfl rfl rfl rfl (by rw [escapeBase, escapeLength]; decide)
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem atc42 (h : Compiled.Cursor (escapeCode ed) origin s 0xc42) :
    ∃ t, Compiled.Cursor (escapeCode ed) origin t 0xc45 ∧
      gpr t = setReg (gpr s) 0 ((dword s 0 &&& 1).setWidth 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0xc45
    (and_r32_imm8_effect_step 0x100000c42 0xe0 0x1 (by decide) (by decide))
    (and_r32_imm8_effect_exact 0x100000c42 0xe0 0x1 (by decide) (by decide))
    h.rip rfl rfl rfl rfl (by rw [escapeBase, escapeLength]; decide)
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem atc45 (h : Compiled.Cursor (escapeCode ed) origin s 0xc45) :
    ∃ t, Compiled.Cursor (escapeCode ed) origin t 0xc49 ∧
      gpr t = setReg (gpr s) 4 (gpr s 4 + 8) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0xc49
    (add_r64_imm8_effect_step 0x100000c45 0x48 0xc4 0x8 (by decide) (by decide) (by decide))
    (add_r64_imm8_effect_exact 0x100000c45 0x48 0xc4 0x8 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl (by rw [escapeBase, escapeLength]; decide)
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 4) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 4,.flags,.rip]; simp; exact ne) rfl

end JobChannel.Controller
