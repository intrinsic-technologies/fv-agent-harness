import Harness.Proofs.Controller.ParseCode
import X86Proofs.Instructions.Add.Generated.RR.Triple
import X86Proofs.Instructions.Branch.Triple
import X86Proofs.Instructions.Cmp.Generated.Imm32.Triple
import X86Proofs.Instructions.Cmp.Generated.RR.Triple
import X86Proofs.Instructions.Mov.Triple
import X86Proofs.Instructions.Movzx.Generated.RR8.Triple
import X86Proofs.Instructions.Sub.Generated.RR.Triple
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

variable {origin : X86.State σ}

theorem at631 (h : Compiled.Cursor parseCode origin s 0x631) :
    ∃ t, Compiled.Cursor parseCode origin t 0x635 ∧
      gpr t = setReg (gpr s) 6 ((octet s 13).setWidth 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x635
    (movzx_r32_r8_rex_effect_step 0x100000631 0x41 (by decide) 0xf5 (by decide))
    (movzx_r32_r8_rex_effect_exact 0x100000631 0x41 (by decide) 0xf5 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem at635 (h : Compiled.Cursor parseCode origin s 0x635) :
    ∃ t, Compiled.Cursor parseCode origin t 0x637 ∧
      gpr t = setReg (gpr s) 2 ((dword s 7).setWidth 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x637
    (mov_r32_r32_effect_step 0x100000635 0xfa (by decide))
    (mov_r32_r32_effect_exact 0x100000635 0xfa (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem at637 (h : Compiled.Cursor parseCode origin s 0x637) :
    ∃ t, Compiled.Cursor parseCode origin t 0x639 ∧
      gpr t = setReg (gpr s) 2 ((dword s 2 - dword s 3).setWidth 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x639
    (sub_r32_r32_effect_step 0x100000637 0xda (by decide))
    (sub_r32_r32_effect_exact 0x100000637 0xda (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.flags,.rip]; simp; exact ne) rfl

theorem at639 (h : Compiled.Cursor parseCode origin s 0x639) :
    ∃ t, Compiled.Cursor parseCode origin t 0x63b ∧
      gpr t = gpr s ∧
      cond t 2 = decide ((dword s 2).toNat < (dword s 6).toNat) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x63b
    (cmp_r32_r32_effect_step 0x100000639 0xf2 (by decide))
    (cmp_r32_r32_effect_exact 0x100000639 0xf2 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 2) (dword s 6) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_2,f,Refine.cmpSpec_CF]

theorem at63b [DataModel σ] (h : Compiled.Cursor parseCode origin s 0x63b) :
    ∃ t, Compiled.Cursor parseCode origin t (if cond s 2 then 0x649 else 0x63d) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := Compiled.exec h (if cond s 2 then 0x649 else 0x63d)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000063b) (jcc_rel8_effect_step 0x10000063b 2 0xc) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000063b) (jcc_rel8_effect_exact 0x10000063b 2 0xc) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl
    (by change (if cond s 2 then pcAt 0x649 else pcAt 0x63d) = _
        cases cond s 2 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem at63d (h : Compiled.Cursor parseCode origin s 0x63d) :
    ∃ t, Compiled.Cursor parseCode origin t 0x644 ∧
      gpr t = gpr s ∧
      cond t 6 = decide ((dword s 12).toNat ≤ 0xfff) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x644
    (cmp_r32_imm32_rex_effect_step 0x10000063d 0x41 0xfc 0xfff (by decide) (by decide) (by decide))
    (cmp_r32_imm32_rex_effect_exact 0x10000063d 0x41 0xfc 0xfff (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 12) 0xfff := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_6,f,Refine.cmpSpec_CF,cmpSpec_ZF,Refine.toNat_lt_or_beq]
    rfl

theorem at644 [DataModel σ] (h : Compiled.Cursor parseCode origin s 0x644) :
    ∃ t, Compiled.Cursor parseCode origin t (if cond s 6 then 0x651 else 0x646) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := Compiled.exec h (if cond s 6 then 0x651 else 0x646)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000644) (jcc_rel8_effect_step 0x100000644 6 0xb) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000644) (jcc_rel8_effect_exact 0x100000644 6 0xb) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl
    (by change (if cond s 6 then pcAt 0x651 else pcAt 0x646) = _
        cases cond s 6 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem at659 (h : Compiled.Cursor parseCode origin s 0x659) :
    ∃ t, Compiled.Cursor parseCode origin t 0x65c ∧
      gpr t = setReg (gpr s) 9 ((dword s 3).setWidth 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x65c
    (mov_r32_r32_rex_effect_step 0x100000659 0x41 0xd9 (by decide) (by decide))
    (mov_r32_r32_rex_effect_exact 0x100000659 0x41 0xd9 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 9) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 9,.rip]; simp; exact ne) rfl

theorem at65c (h : Compiled.Cursor parseCode origin s 0x65c) :
    ∃ t, Compiled.Cursor parseCode origin t 0x65f ∧
      gpr t = setReg (gpr s) 9 (gpr s 9 + gpr s 11) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x65f
    (add_r64_r64_effect_step 0x10000065c 0x4d 0xd9 (by decide) (by decide))
    (add_r64_r64_effect_exact 0x10000065c 0x4d 0xd9 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 9) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 9,.flags,.rip]; simp; exact ne) rfl

theorem at65f (h : Compiled.Cursor parseCode origin s 0x65f) :
    ∃ t, Compiled.Cursor parseCode origin t 0x662 ∧
      gpr t = setReg (gpr s) 2 ((dword s 12).setWidth 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x662
    (mov_r32_r32_rex_effect_step 0x10000065f 0x44 0xe2 (by decide) (by decide))
    (mov_r32_r32_rex_effect_exact 0x10000065f 0x44 0xe2 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem at66a (h : Compiled.Cursor parseCode origin s 0x66a) :
    ∃ t, Compiled.Cursor parseCode origin t 0x66d ∧
      gpr t = gpr s ∧
      cond t 4 = (dword s 12 == 0) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x66d
    (test_r32_r32_rex_effect_step 0x10000066a 0x45 0xe4 (by decide) (by decide))
    (test_r32_r32_rex_effect_exact 0x10000066a 0x45 0xe4 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have z : (CoreTransfer.status t).ZF = ((dword s 12 &&& dword s 12) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,z,BitVec.and_self]

theorem at66d [DataModel σ] (h : Compiled.Cursor parseCode origin s 0x66d) :
    ∃ t, Compiled.Cursor parseCode origin t (if cond s 4 then 0x6fe else 0x673) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := Compiled.exec h (if cond s 4 then 0x6fe else 0x673)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000066d) (jcc_rel32_effect_step 0x10000066d 4 0x8b) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000066d) (jcc_rel32_effect_exact 0x10000066d 4 0x8b) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl
    (by change (if cond s 4 then pcAt 0x6fe else pcAt 0x673) = _
        cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

end JobChannel.Controller
