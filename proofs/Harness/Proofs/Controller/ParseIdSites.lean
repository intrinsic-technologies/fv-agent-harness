import Harness.Proofs.Controller.ParseCode
import X86Proofs.Instructions.Add.Generated.Imm8.Triple
import X86Proofs.Instructions.Branch.Triple
import X86Proofs.Instructions.Cmp.Generated.R8Imm8.Triple
import X86Proofs.Instructions.Cmp.Generated.RR.Triple
import X86Proofs.Instructions.Lea.Generated.RM.Triple
import X86Proofs.Instructions.Mov.Triple
import X86Proofs.Instructions.Movzx.Generated.RM8.Triple
import X86Proofs.Instructions.Xor.Generated.RR.Triple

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

theorem at607 (h : Compiled.Cursor parseCode origin s 0x607) :
    ∃ t, Compiled.Cursor parseCode origin t 0x609 ∧
      gpr t = gpr s ∧
      cond t 4 = ((dword s 2) == (dword s 7)) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x609
    (cmp_r32_r32_effect_step 0x100000607 0xfa (by decide))
    (cmp_r32_r32_effect_exact 0x100000607 0xfa (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 2) (dword s 7) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF]

theorem at609 [DataModel σ] (h : Compiled.Cursor parseCode origin s 0x609) :
    ∃ t, Compiled.Cursor parseCode origin t (if cond s 4 then 0x54a else 0x60f) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := Compiled.exec h (if cond s 4 then 0x54a else 0x60f)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000609) (jcc_rel32_effect_step 0x100000609 4 0xffffff3b) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000609) (jcc_rel32_effect_exact 0x100000609 4 0xffffff3b) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl
    (by change (if cond s 4 then pcAt 0x54a else pcAt 0x60f) = _
        cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem at60f (h : Compiled.Cursor parseCode origin s 0x60f) :
    ∃ t, Compiled.Cursor parseCode origin t 0x612 ∧
      gpr t = setReg (gpr s) 3 ((dword s 3 + 2).setWidth 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x612
    (add_r32_imm8_effect_step 0x10000060f 0xc3 0x2 (by decide) (by decide))
    (add_r32_imm8_effect_exact 0x10000060f 0xc3 0x2 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 3) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 3,.flags,.rip]; simp; exact ne) rfl

theorem at612 (h : Compiled.Cursor parseCode origin s 0x612) :
    ∃ t, Compiled.Cursor parseCode origin t 0x614 ∧
      gpr t = setReg (gpr s) 2 ((dword s 2).setWidth 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x614
    (mov_r32_r32_effect_step 0x100000612 0xd2 (by decide))
    (mov_r32_r32_effect_exact 0x100000612 0xd2 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem at614 [DataModel σ] (h : Compiled.Cursor parseCode origin s 0x614)
    (read : DataReadable s (gpr s 2 + (gpr s 11 <<< 0) + 0) 1) :
    ∃ t, Compiled.Cursor parseCode origin t 0x619 ∧
      gpr t = setReg (gpr s) 13 ((memLoad s.external (gpr s 2 + (gpr s 11 <<< 0) + 0) 8).setWidth 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x619
    (movzx_r32_m8_rex_effect_step_data 0x100000614 0x46 (by decide) 5 (.sib 2 (some 11) 0 .none) (by decide) (by decide) (by decide))
    (movzx_r32_m8_rex_effect_exact_data 0x100000614 0x46 (by decide) 5 (.sib 2 (some 11) 0 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,read⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 13) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 13,.rip]; simp; exact ne) rfl

theorem at61e (h : Compiled.Cursor parseCode origin s 0x61e) :
    ∃ t, Compiled.Cursor parseCode origin t 0x622 ∧
      gpr t = setReg (gpr s) 2 ((((gpr s 13 + -65#64).setWidth 32)).setWidth 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x622
    (lea_r32_rex_effect_step 0x10000061e 0x41 (by decide) 2 (.base 13 (.d8 0xbf)) (by decide) (by decide) (by decide))
    (lea_r32_rex_effect_exact 0x10000061e 0x41 (by decide) 2 (.base 13 (.d8 0xbf)) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem at622 (h : Compiled.Cursor parseCode origin s 0x622) :
    ∃ t, Compiled.Cursor parseCode origin t 0x625 ∧
      gpr t = setReg (gpr s) 8 ((dword s 8 ^^^ dword s 8).setWidth 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x625
    (xor_r32_r32_rex_effect_step 0x100000622 0x45 0xc0 (by decide) (by decide))
    (xor_r32_r32_rex_effect_exact 0x100000622 0x45 0xc0 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 8) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 8,.flags,.rip]; simp; exact ne) rfl

theorem at625 (h : Compiled.Cursor parseCode origin s 0x625) :
    ∃ t, Compiled.Cursor parseCode origin t 0x628 ∧
      gpr t = gpr s ∧
      cond t 2 = decide ((octet s 2).toNat < 0xc0) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x628
    (cmp_r8_imm8_effect_step 0x100000625 0xfa 0xc0 (by decide) (by decide) (by decide))
    (cmp_r8_imm8_effect_exact 0x100000625 0xfa 0xc0 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (octet s 2) 0xc0 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_2,f,Refine.cmpSpec_CF]
    rfl

theorem at628 [DataModel σ] (h : Compiled.Cursor parseCode origin s 0x628) :
    ∃ t, Compiled.Cursor parseCode origin t (if cond s 2 then 0x7f1 else 0x62e) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := Compiled.exec h (if cond s 2 then 0x7f1 else 0x62e)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000628) (jcc_rel32_effect_step 0x100000628 2 0x1c3) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000628) (jcc_rel32_effect_exact 0x100000628 2 0x1c3) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl
    (by change (if cond s 2 then pcAt 0x7f1 else pcAt 0x62e) = _
        cases cond s 2 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

end JobChannel.Controller
