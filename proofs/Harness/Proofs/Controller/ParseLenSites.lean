import Harness.Proofs.Controller.ParseCode
import X86Proofs.Instructions.Add.Generated.Imm8.Triple
import X86Proofs.Instructions.Branch.Triple
import X86Proofs.Instructions.Cmp.Generated.Imm8.Triple
import X86Proofs.Instructions.Cmp.Generated.RR.Triple
import X86Proofs.Instructions.Lea.Generated.RM.Triple
import X86Proofs.Instructions.Mov.Triple
import X86Proofs.Instructions.MovLoad.Triple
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

theorem at57a (h : Compiled.Cursor parseCode origin s 0x57a) :
    ∃ t, Compiled.Cursor parseCode origin t 0x57c ∧
      gpr t = setReg (gpr s) 2 ((dword s 7).setWidth 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x57c
    (mov_r32_r32_effect_step 0x10000057a 0xfa (by decide))
    (mov_r32_r32_effect_exact 0x10000057a 0xfa (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem at57c (h : Compiled.Cursor parseCode origin s 0x57c) :
    ∃ t, Compiled.Cursor parseCode origin t 0x57e ∧
      gpr t = setReg (gpr s) 2 ((dword s 2 - dword s 3).setWidth 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x57e
    (sub_r32_r32_effect_step 0x10000057c 0xda (by decide))
    (sub_r32_r32_effect_exact 0x10000057c 0xda (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.flags,.rip]; simp; exact ne) rfl

theorem at57e (h : Compiled.Cursor parseCode origin s 0x57e) :
    ∃ t, Compiled.Cursor parseCode origin t 0x581 ∧
      gpr t = gpr s ∧
      cond t 2 = decide ((dword s 2).toNat < 0x4) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x581
    (cmp_r32_imm8_effect_step 0x10000057e 0xfa 0x4 (by decide) (by decide))
    (cmp_r32_imm8_effect_exact 0x10000057e 0xfa 0x4 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 2) 0x4 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_2,f,Refine.cmpSpec_CF]
    rfl

theorem at581 [DataModel σ] (h : Compiled.Cursor parseCode origin s 0x581) :
    ∃ t, Compiled.Cursor parseCode origin t (if cond s 2 then 0x524 else 0x583) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := Compiled.exec h (if cond s 2 then 0x524 else 0x583)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000581) (jcc_rel8_effect_step 0x100000581 2 0xa1) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000581) (jcc_rel8_effect_exact 0x100000581 2 0xa1) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl
    (by change (if cond s 2 then pcAt 0x524 else pcAt 0x583) = _
        cases cond s 2 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem at583 (h : Compiled.Cursor parseCode origin s 0x583) :
    ∃ t, Compiled.Cursor parseCode origin t 0x585 ∧
      gpr t = setReg (gpr s) 2 ((dword s 3).setWidth 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x585
    (mov_r32_r32_effect_step 0x100000583 0xda (by decide))
    (mov_r32_r32_effect_exact 0x100000583 0xda (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem at585 [DataModel σ] (h : Compiled.Cursor parseCode origin s 0x585)
    (read : DataReadable s (gpr s 2 + (gpr s 11 <<< 0) + 0) 4) :
    ∃ t, Compiled.Cursor parseCode origin t 0x589 ∧
      gpr t = setReg (gpr s) 13 ((memLoad s.external (gpr s 2 + (gpr s 11 <<< 0) + 0) 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x589
    (mov_r32_m32_effect_step_data 0x100000585 0x46 (by decide) 5 (.sib 2 (some 11) 0 .none) (by decide) (by decide) (by decide))
    (mov_r32_m32_effect_exact_data 0x100000585 0x46 (by decide) 5 (.sib 2 (some 11) 0 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,read⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 13) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 13,.rip]; simp; exact ne) rfl

theorem at58e (h : Compiled.Cursor parseCode origin s 0x58e) :
    ∃ t, Compiled.Cursor parseCode origin t 0x591 ∧
      gpr t = setReg (gpr s) 3 ((dword s 3 + 4).setWidth 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x591
    (add_r32_imm8_effect_step 0x10000058e 0xc3 0x4 (by decide) (by decide))
    (add_r32_imm8_effect_exact 0x10000058e 0xc3 0x4 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 3) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 3,.flags,.rip]; simp; exact ne) rfl

theorem at596 (h : Compiled.Cursor parseCode origin s 0x596) :
    ∃ t, Compiled.Cursor parseCode origin t 0x598 ∧
      gpr t = setReg (gpr s) 1 ((dword s 7).setWidth 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x598
    (mov_r32_r32_effect_step 0x100000596 0xf9 (by decide))
    (mov_r32_r32_effect_exact 0x100000596 0xf9 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem at598 (h : Compiled.Cursor parseCode origin s 0x598) :
    ∃ t, Compiled.Cursor parseCode origin t 0x59a ∧
      gpr t = setReg (gpr s) 1 ((dword s 1 - dword s 3).setWidth 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x59a
    (sub_r32_r32_effect_step 0x100000598 0xd9 (by decide))
    (sub_r32_r32_effect_exact 0x100000598 0xd9 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl

theorem at59a (h : Compiled.Cursor parseCode origin s 0x59a) :
    ∃ t, Compiled.Cursor parseCode origin t 0x59e ∧
      gpr t = setReg (gpr s) 2 ((((gpr s 13 + -1#64).setWidth 32)).setWidth 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x59e
    (lea_r32_rex_effect_step 0x10000059a 0x41 (by decide) 2 (.base 13 (.d8 0xff)) (by decide) (by decide) (by decide))
    (lea_r32_rex_effect_exact 0x10000059a 0x41 (by decide) 2 (.base 13 (.d8 0xff)) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem at59e (h : Compiled.Cursor parseCode origin s 0x59e) :
    ∃ t, Compiled.Cursor parseCode origin t 0x5a0 ∧
      gpr t = gpr s ∧
      cond t 3 = !decide ((dword s 2).toNat < (dword s 1).toNat) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x5a0
    (cmp_r32_r32_effect_step 0x10000059e 0xca (by decide))
    (cmp_r32_r32_effect_exact 0x10000059e 0xca (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 2) (dword s 1) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_3,f,Refine.cmpSpec_CF]

theorem at5a0 [DataModel σ] (h : Compiled.Cursor parseCode origin s 0x5a0) :
    ∃ t, Compiled.Cursor parseCode origin t (if cond s 3 then 0x524 else 0x5a2) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := Compiled.exec h (if cond s 3 then 0x524 else 0x5a2)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000005a0) (jcc_rel8_effect_step 0x1000005a0 3 0x82) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000005a0) (jcc_rel8_effect_exact 0x1000005a0 3 0x82) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl
    (by change (if cond s 3 then pcAt 0x524 else pcAt 0x5a2) = _
        cases cond s 3 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

end JobChannel.Controller
