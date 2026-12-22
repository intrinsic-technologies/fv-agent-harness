import Harness.Proofs.Controller.ParseCode
import X86Proofs.Instructions.Add.Generated.RR.Triple
import X86Proofs.Instructions.Branch.Triple
import X86Proofs.Instructions.Cmp.Generated.AccImm8.Triple
import X86Proofs.Instructions.Cmp.Generated.Imm32.Triple
import X86Proofs.Instructions.Mov.Triple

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

theorem at5a2 (h : Compiled.Cursor parseCode origin s 0x5a2) :
    ∃ t, Compiled.Cursor parseCode origin t 0x5a4 ∧
      gpr t = gpr s ∧
      cond t 4 = ((octet s 0) == 0x7) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x5a4
    (cmp_al_imm8_effect_step 0x1000005a2 0x7)
    (cmp_al_imm8_effect_exact 0x1000005a2 0x7)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (octet s 0) 0x7 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF]

theorem at5a4 [DataModel σ] (h : Compiled.Cursor parseCode origin s 0x5a4) :
    ∃ t, Compiled.Cursor parseCode origin t (if cond s 4 then 0x5b3 else 0x5a6) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := Compiled.exec h (if cond s 4 then 0x5b3 else 0x5a6)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000005a4) (jcc_rel8_effect_step 0x1000005a4 4 0xd) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000005a4) (jcc_rel8_effect_exact 0x1000005a4 4 0xd) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl
    (by change (if cond s 4 then pcAt 0x5b3 else pcAt 0x5a6) = _
        cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem at5a6 (h : Compiled.Cursor parseCode origin s 0x5a6) :
    ∃ t, Compiled.Cursor parseCode origin t 0x5ad ∧
      gpr t = gpr s ∧
      cond t 7 = !decide ((dword s 13).toNat ≤ 0x10000) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x5ad
    (cmp_r32_imm32_rex_effect_step 0x1000005a6 0x41 0xfd 0x10000 (by decide) (by decide) (by decide))
    (cmp_r32_imm32_rex_effect_exact 0x1000005a6 0x41 0xfd 0x10000 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 13) 0x10000 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_7,f,Refine.cmpSpec_CF,cmpSpec_ZF,Refine.toNat_lt_or_beq]
    rfl

theorem at5ad [DataModel σ] (h : Compiled.Cursor parseCode origin s 0x5ad) :
    ∃ t, Compiled.Cursor parseCode origin t (if cond s 7 then 0x524 else 0x5b3) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := Compiled.exec h (if cond s 7 then 0x524 else 0x5b3)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000005ad) (jcc_rel32_effect_step 0x1000005ad 7 0xffffff71) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000005ad) (jcc_rel32_effect_exact 0x1000005ad 7 0xffffff71) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl
    (by change (if cond s 7 then pcAt 0x524 else pcAt 0x5b3) = _
        cases cond s 7 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem at5b3 (h : Compiled.Cursor parseCode origin s 0x5b3) :
    ∃ t, Compiled.Cursor parseCode origin t 0x5b5 ∧
      gpr t = setReg (gpr s) 0 ((dword s 3).setWidth 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x5b5
    (mov_r32_r32_effect_step 0x1000005b3 0xd8 (by decide))
    (mov_r32_r32_effect_exact 0x1000005b3 0xd8 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem at5b5 (h : Compiled.Cursor parseCode origin s 0x5b5) :
    ∃ t, Compiled.Cursor parseCode origin t 0x5b8 ∧
      gpr t = setReg (gpr s) 0 (gpr s 0 + gpr s 11) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x5b8
    (add_r64_r64_effect_step 0x1000005b5 0x4c 0xd8 (by decide) (by decide))
    (add_r64_r64_effect_exact 0x1000005b5 0x4c 0xd8 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem at5bb (h : Compiled.Cursor parseCode origin s 0x5bb) :
    ∃ t, Compiled.Cursor parseCode origin t 0x5be ∧
      gpr t = setReg (gpr s) 7 (gpr s 0) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x5be
    (mov_r64_r64_effect_step 0x1000005bb 0x48 0xc7 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x1000005bb 0x48 0xc7 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem at5c1 (h : Compiled.Cursor parseCode origin s 0x5c1) :
    ∃ t, Compiled.Cursor parseCode origin t 0x5c4 ∧
      gpr t = setReg (gpr s) 6 ((dword s 13).setWidth 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x5c4
    (mov_r32_r32_rex_effect_step 0x1000005c1 0x44 0xee (by decide) (by decide))
    (mov_r32_r32_rex_effect_exact 0x1000005c1 0x44 0xee (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem at5c8 (h : Compiled.Cursor parseCode origin s 0x5c8) :
    ∃ t, Compiled.Cursor parseCode origin t 0x5cb ∧
      gpr t = setReg (gpr s) 12 (gpr s 9) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x5cb
    (mov_r64_r64_effect_step 0x1000005c8 0x4d 0xcc (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x1000005c8 0x4d 0xcc (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 12) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 12,.rip]; simp; exact ne) rfl

end JobChannel.Controller
