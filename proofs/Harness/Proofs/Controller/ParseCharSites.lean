import Harness.Proofs.Controller.ParseCode
import X86Proofs.Instructions.Add.Generated.R8Imm8.Triple
import X86Proofs.Instructions.And.Generated.R8Imm8.Triple
import X86Proofs.Instructions.Branch.Triple
import X86Proofs.Instructions.Cmp.Generated.R8Imm8.Triple
import X86Proofs.Instructions.Lea.Generated.RM.Triple
import X86Proofs.Instructions.Mov.Triple
import X86Proofs.Instructions.Movzx.Generated.RM8.Triple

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

theorem at756 [DataModel σ] (h : Compiled.Cursor parseCode origin s 0x756)
    (read : DataReadable s (gpr s 9 + (gpr s 13 <<< 0) + (-1#64)) 1) :
    ∃ t, Compiled.Cursor parseCode origin t 0x75c ∧
      gpr t = setReg (gpr s) 2 ((memLoad s.external (gpr s 9 + (gpr s 13 <<< 0) + (-1#64)) 8).setWidth 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x75c
    (movzx_r32_m8_rex_effect_step_data 0x100000756 0x43 (by decide) 2 (.sib 9 (some 13) 0 (.d8 0xff)) (by decide) (by decide) (by decide))
    (movzx_r32_m8_rex_effect_exact_data 0x100000756 0x43 (by decide) 2 (.sib 9 (some 13) 0 (.d8 0xff)) (by decide) (by decide) (by decide))
    ⟨h.rip,read⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem at75c (h : Compiled.Cursor parseCode origin s 0x75c) :
    ∃ t, Compiled.Cursor parseCode origin t 0x760 ∧
      gpr t = setReg (gpr s) 12 ((((gpr s 2 + -58#64).setWidth 32)).setWidth 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x760
    (lea_r32_rex_effect_step 0x10000075c 0x44 (by decide) 4 (.base 2 (.d8 0xc6)) (by decide) (by decide) (by decide))
    (lea_r32_rex_effect_exact 0x10000075c 0x44 (by decide) 4 (.base 2 (.d8 0xc6)) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 12) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 12,.rip]; simp; exact ne) rfl

theorem at760 (h : Compiled.Cursor parseCode origin s 0x760) :
    ∃ t, Compiled.Cursor parseCode origin t 0x764 ∧
      gpr t = gpr s ∧
      cond t 7 = !decide ((octet s 12).toNat ≤ 0xf5) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x764
    (cmp_r8_imm8_rex_effect_step 0x100000760 0x41 0xfc 0xf5 (by decide) (by decide) (by decide))
    (cmp_r8_imm8_rex_effect_exact 0x100000760 0x41 0xfc 0xf5 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (octet s 12) 0xf5 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_7,f,Refine.cmpSpec_CF,cmpSpec_ZF,Refine.toNat_lt_or_beq]
    rfl

theorem at764 [DataModel σ] (h : Compiled.Cursor parseCode origin s 0x764) :
    ∃ t, Compiled.Cursor parseCode origin t (if cond s 7 then 0x730 else 0x766) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := Compiled.exec h (if cond s 7 then 0x730 else 0x766)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000764) (jcc_rel8_effect_step 0x100000764 7 0xca) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000764) (jcc_rel8_effect_exact 0x100000764 7 0xca) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl
    (by change (if cond s 7 then pcAt 0x730 else pcAt 0x766) = _
        cases cond s 7 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem at766 (h : Compiled.Cursor parseCode origin s 0x766) :
    ∃ t, Compiled.Cursor parseCode origin t 0x769 ∧
      gpr t = setReg (gpr s) 12 ((dword s 2).setWidth 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x769
    (mov_r32_r32_rex_effect_step 0x100000766 0x41 0xd4 (by decide) (by decide))
    (mov_r32_r32_rex_effect_exact 0x100000766 0x41 0xd4 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 12) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 12,.rip]; simp; exact ne) rfl

theorem at769 (h : Compiled.Cursor parseCode origin s 0x769) :
    ∃ t, Compiled.Cursor parseCode origin t 0x76d ∧
      gpr t = setReg (gpr s) 12 (mergeGPR 8 (octet s 12 &&& 223) (gpr s 12)) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x76d
    (and_r8_imm8_rex_effect_step 0x100000769 0x41 0xe4 0xdf (by decide) (by decide) (by decide))
    (and_r8_imm8_rex_effect_exact 0x100000769 0x41 0xe4 0xdf (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 12) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 12,.flags,.rip]; simp; exact ne) rfl

theorem at76d (h : Compiled.Cursor parseCode origin s 0x76d) :
    ∃ t, Compiled.Cursor parseCode origin t 0x771 ∧
      gpr t = setReg (gpr s) 12 (mergeGPR 8 (octet s 12 + 165) (gpr s 12)) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x771
    (add_r8_imm8_rex_effect_step 0x10000076d 0x41 0xc4 0xa5 (by decide) (by decide) (by decide))
    (add_r8_imm8_rex_effect_exact 0x10000076d 0x41 0xc4 0xa5 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 12) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 12,.flags,.rip]; simp; exact ne) rfl

theorem at771 (h : Compiled.Cursor parseCode origin s 0x771) :
    ∃ t, Compiled.Cursor parseCode origin t 0x775 ∧
      gpr t = gpr s ∧
      cond t 7 = !decide ((octet s 12).toNat ≤ 0xe5) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x775
    (cmp_r8_imm8_rex_effect_step 0x100000771 0x41 0xfc 0xe5 (by decide) (by decide) (by decide))
    (cmp_r8_imm8_rex_effect_exact 0x100000771 0x41 0xfc 0xe5 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (octet s 12) 0xe5 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_7,f,Refine.cmpSpec_CF,cmpSpec_ZF,Refine.toNat_lt_or_beq]
    rfl

theorem at775 [DataModel σ] (h : Compiled.Cursor parseCode origin s 0x775) :
    ∃ t, Compiled.Cursor parseCode origin t (if cond s 7 then 0x730 else 0x777) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := Compiled.exec h (if cond s 7 then 0x730 else 0x777)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000775) (jcc_rel8_effect_step 0x100000775 7 0xb9) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000775) (jcc_rel8_effect_exact 0x100000775 7 0xb9) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl
    (by change (if cond s 7 then pcAt 0x730 else pcAt 0x777) = _
        cases cond s 7 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

end JobChannel.Controller
