import Harness.Proofs.Controller.UtfCode
import X86Proofs.Instructions.Branch.Triple
import X86Proofs.Instructions.Cmov.Generated.RR.Triple
import X86Proofs.Instructions.Cmp.Generated.Imm32.Triple
import X86Proofs.Instructions.Cmp.Generated.R8Imm8.Triple
import X86Proofs.Instructions.Mov.Triple
import X86Proofs.Instructions.Sbb.Generated.Imm8.Triple
import X86Proofs.Instructions.Sub.Generated.RR.Triple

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

theorem ata30 (h : Compiled.Cursor utfCode origin s 0xa30) :
    ∃ t, Compiled.Cursor utfCode origin t 0xa34 ∧
      gpr t = gpr s ∧
      (CoreTransfer.status t).CF = decide ((octet s 9).toNat < 0xf0) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0xa34
    (cmp_r8_imm8_rex_effect_step 0x100000a30 0x41 0xf9 0xf0 (by decide) (by decide) (by decide))
    (cmp_r8_imm8_rex_effect_exact 0x100000a30 0x41 0xf9 0xf0 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (octet s 9) 0xf0 := sameFlags e.flags
    rw [f,Refine.cmpSpec_CF]
    rfl

theorem ata34 (h : Compiled.Cursor utfCode origin s 0xa34) :
    ∃ t, Compiled.Cursor utfCode origin t 0xa39 ∧
      gpr t = setReg (gpr s) 2 0x3 ∧
      CoreTransfer.status t = CoreTransfer.status s := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0xa39
    (mov_r32_imm32_effect_step 0x100000a34 0xba (by decide) 0x3)
    (mov_r32_imm32_effect_exact 0x100000a34 0xba (by decide) 0x3)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · refine written (t := t) (s := s) (d := 2) e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl
  · exact e.agrees.agree .flags (by change _ ∉ [Component.reg 2,.rip]; decide) rfl

theorem ata39 (h : Compiled.Cursor utfCode origin s 0xa39) :
    ∃ t, Compiled.Cursor utfCode origin t 0xa3c ∧
      gpr t = setReg (gpr s) 2 ((dword s 2 - (0 + BitVec.ofNat 32 (CoreTransfer.status s).CF.toNat)).setWidth 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0xa3c
    (X86Proofs.Lift.StepEffect.atFlags fun c => (sbb_r32_imm8_effect_step 0x100000a39 0xda 0x0 c (by decide) (by decide)))
    (X86Proofs.Lift.StepExact.atFlags fun c => (sbb_r32_imm8_effect_exact 0x100000a39 0xda 0x0 c (by decide) (by decide)))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.flags,.rip]; simp; exact ne) rfl

theorem ata3c (h : Compiled.Cursor utfCode origin s 0xa3c) :
    ∃ t, Compiled.Cursor utfCode origin t 0xa40 ∧
      gpr t = gpr s ∧
      cond t 2 = decide ((octet s 9).toNat < 0xe0) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0xa40
    (cmp_r8_imm8_rex_effect_step 0x100000a3c 0x41 0xf9 0xe0 (by decide) (by decide) (by decide))
    (cmp_r8_imm8_rex_effect_exact 0x100000a3c 0x41 0xf9 0xe0 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (octet s 9) 0xe0 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_2,f,Refine.cmpSpec_CF]
    rfl

theorem ata40 (h : Compiled.Cursor utfCode origin s 0xa40) :
    ∃ t, Compiled.Cursor utfCode origin t 0xa43 ∧
      gpr t = setReg (gpr s) 2 ((if cond s 2 then dword s 0 else dword s 2).setWidth 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0xa43
    (X86Proofs.Lift.StepEffect.atFlags fun c => (cmov_r32_r32_effect_step 0x100000a40 2 0xd0 (by decide) c))
    (X86Proofs.Lift.StepExact.atFlags fun c => (cmov_r32_r32_effect_exact 0x100000a40 2 0xd0 (by decide) c))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem ata43 (h : Compiled.Cursor utfCode origin s 0xa43) :
    ∃ t, Compiled.Cursor utfCode origin t 0xa46 ∧
      gpr t = setReg (gpr s) 8 ((dword s 6).setWidth 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0xa46
    (mov_r32_r32_rex_effect_step 0x100000a43 0x41 0xf0 (by decide) (by decide))
    (mov_r32_r32_rex_effect_exact 0x100000a43 0x41 0xf0 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 8) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 8,.rip]; simp; exact ne) rfl

theorem ata46 (h : Compiled.Cursor utfCode origin s 0xa46) :
    ∃ t, Compiled.Cursor utfCode origin t 0xa49 ∧
      gpr t = setReg (gpr s) 8 ((dword s 8 - dword s 2).setWidth 64) ∧
      cond t 2 = decide ((dword s 8).toNat < (dword s 2).toNat) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0xa49
    (sub_r32_r32_rex_effect_step 0x100000a46 0x41 0xd0 (by decide) (by decide))
    (sub_r32_r32_rex_effect_exact 0x100000a46 0x41 0xd0 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · refine written (t := t) (s := s) (d := 8) e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 8,.flags,.rip]; simp; exact ne) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 8) (dword s 2) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_2,f,Refine.cmpSpec_CF]

theorem ata49 [DataModel σ] (h : Compiled.Cursor utfCode origin s 0xa49) :
    ∃ t, Compiled.Cursor utfCode origin t (if cond s 2 then 0xa02 else 0xa4b) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := Compiled.exec h (if cond s 2 then 0xa02 else 0xa4b)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000a49) (jcc_rel8_effect_step 0x100000a49 2 0xb7) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000a49) (jcc_rel8_effect_exact 0x100000a49 2 0xb7) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl
    (by change (if cond s 2 then pcAt 0xa02 else pcAt 0xa4b) = _
        cases cond s 2 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem ata4b (h : Compiled.Cursor utfCode origin s 0xa4b) :
    ∃ t, Compiled.Cursor utfCode origin t 0xa52 ∧
      gpr t = gpr s ∧
      cond t 15 = !decide ((dword s 9).toInt ≤ 0xef) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0xa52
    (cmp_r32_imm32_rex_effect_step 0x100000a4b 0x41 0xf9 0xef (by decide) (by decide) (by decide))
    (cmp_r32_imm32_rex_effect_exact 0x100000a4b 0x41 0xf9 0xef (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 9) 0xef := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_15,f,cmpSpec_ZF,Refine.cmpSpec_lt,Refine.beq_or_toInt_lt]
    rfl

theorem ata52 [DataModel σ] (h : Compiled.Cursor utfCode origin s 0xa52) :
    ∃ t, Compiled.Cursor utfCode origin t (if cond s 15 then 0xa7f else 0xa54) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := Compiled.exec h (if cond s 15 then 0xa7f else 0xa54)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000a52) (jcc_rel8_effect_step 0x100000a52 15 0x2b) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000a52) (jcc_rel8_effect_exact 0x100000a52 15 0x2b) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl
    (by change (if cond s 15 then pcAt 0xa7f else pcAt 0xa54) = _
        cases cond s 15 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

end JobChannel.Controller
