import Harness.Proofs.Controller.ParseCode
import X86Proofs.Instructions.Branch.Triple
import X86Proofs.Instructions.Cmp.Generated.AccImm8.Triple
import X86Proofs.Instructions.Cmp.Generated.Imm8.Triple
import X86Proofs.Instructions.Lea.Generated.RM.Triple
import X86Proofs.Instructions.Mov.Triple
import X86Proofs.Instructions.Movzx.Generated.RM8.Triple
import X86Proofs.Instructions.Shl.Generated.R.Triple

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

theorem at530 (h : Compiled.Cursor parseCode origin s 0x530) :
    ∃ t, Compiled.Cursor parseCode origin t 0x533 ∧
      gpr t = setReg (gpr s) 1 (gpr s 14) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x533
    (mov_r64_r64_effect_step 0x100000530 0x4c 0xf1 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100000530 0x4c 0xf1 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem at533 (h : Compiled.Cursor parseCode origin s 0x533) :
    ∃ t, Compiled.Cursor parseCode origin t 0x537 ∧
      gpr t = setReg (gpr s) 1 (gpr s 1 <<< 4) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x537
    (shl_r64_imm8_effect_step 0x100000533 0x48 0xe1 0x4 (by decide) (by decide) (by decide))
    (shl_r64_imm8_effect_exact 0x100000533 0x48 0xe1 0x4 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl

theorem at537 (h : Compiled.Cursor parseCode origin s 0x537) :
    ∃ t, Compiled.Cursor parseCode origin t 0x53a ∧
      gpr t = setReg (gpr s) 2 ((((gpr s 3 + 1).setWidth 32)).setWidth 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x53a
    (lea_r32_effect_step 0x100000537 2 (.base 3 (.d8 0x1)) (by decide) (by decide) (by decide))
    (lea_r32_effect_exact 0x100000537 2 (.base 3 (.d8 0x1)) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem at53a (h : Compiled.Cursor parseCode origin s 0x53a) :
    ∃ t, Compiled.Cursor parseCode origin t 0x53c ∧
      gpr t = setReg (gpr s) 0 ((dword s 3).setWidth 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x53c
    (mov_r32_r32_effect_step 0x10000053a 0xd8 (by decide))
    (mov_r32_r32_effect_exact 0x10000053a 0xd8 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem at53c [DataModel σ] (h : Compiled.Cursor parseCode origin s 0x53c)
    (read : DataReadable s (gpr s 0 + (gpr s 11 <<< 0) + 0) 1) :
    ∃ t, Compiled.Cursor parseCode origin t 0x541 ∧
      gpr t = setReg (gpr s) 0 ((memLoad s.external (gpr s 0 + (gpr s 11 <<< 0) + 0) 8).setWidth 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x541
    (movzx_r32_m8_rex_effect_step_data 0x10000053c 0x42 (by decide) 0 (.sib 0 (some 11) 0 .none) (by decide) (by decide) (by decide))
    (movzx_r32_m8_rex_effect_exact_data 0x10000053c 0x42 (by decide) 0 (.sib 0 (some 11) 0 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,read⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem at545 (h : Compiled.Cursor parseCode origin s 0x545) :
    ∃ t, Compiled.Cursor parseCode origin t 0x548 ∧
      gpr t = gpr s ∧
      cond t 6 = decide ((dword s 0).toNat ≤ 0x7) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x548
    (cmp_r32_imm8_effect_step 0x100000545 0xf8 0x7 (by decide) (by decide))
    (cmp_r32_imm8_effect_exact 0x100000545 0xf8 0x7 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 0) 0x7 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_6,f,Refine.cmpSpec_CF,cmpSpec_ZF,Refine.toNat_lt_or_beq]
    rfl

theorem at548 [DataModel σ] (h : Compiled.Cursor parseCode origin s 0x548) :
    ∃ t, Compiled.Cursor parseCode origin t (if cond s 6 then 0x570 else 0x54a) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := Compiled.exec h (if cond s 6 then 0x570 else 0x54a)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000548) (jcc_rel8_effect_step 0x100000548 6 0x26) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000548) (jcc_rel8_effect_exact 0x100000548 6 0x26) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl
    (by change (if cond s 6 then pcAt 0x570 else pcAt 0x54a) = _
        cases cond s 6 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem at570 (h : Compiled.Cursor parseCode origin s 0x570) :
    ∃ t, Compiled.Cursor parseCode origin t 0x572 ∧
      gpr t = gpr s ∧
      cond t 5 = !((octet s 0) == 0x7) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x572
    (cmp_al_imm8_effect_step 0x100000570 0x7)
    (cmp_al_imm8_effect_exact 0x100000570 0x7)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (octet s 0) 0x7 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

theorem at572 [DataModel σ] (h : Compiled.Cursor parseCode origin s 0x572) :
    ∃ t, Compiled.Cursor parseCode origin t (if cond s 5 then 0x607 else 0x578) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := Compiled.exec h (if cond s 5 then 0x607 else 0x578)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000572) (jcc_rel32_effect_step 0x100000572 5 0x8f) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000572) (jcc_rel32_effect_exact 0x100000572 5 0x8f) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl
    (by change (if cond s 5 then pcAt 0x607 else pcAt 0x578) = _
        cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem at578 (h : Compiled.Cursor parseCode origin s 0x578) :
    ∃ t, Compiled.Cursor parseCode origin t 0x57a ∧
      gpr t = setReg (gpr s) 3 ((dword s 2).setWidth 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x57a
    (mov_r32_r32_effect_step 0x100000578 0xd3 (by decide))
    (mov_r32_r32_effect_exact 0x100000578 0xd3 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 3) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 3,.rip]; simp; exact ne) rfl

end JobChannel.Controller
