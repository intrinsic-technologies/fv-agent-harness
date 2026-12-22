import Harness.Proofs.Controller.FirstCode
import X86Proofs.Instructions.Branch.Triple
import X86Proofs.Instructions.Lea.Triple
import X86Proofs.Instructions.Sub.Generated.RR.Triple
import X86Proofs.Instructions.Inc.Generated.R.Triple
import X86Proofs.Instructions.Mov.Triple
import X86Proofs.Instructions.MovLoad.Triple
import X86Proofs.Instructions.NopMem.Triple
import X86Proofs.Instructions.Test.Generated.RR.Triple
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

theorem at96 (h : Compiled.Cursor sendCode origin s 0x96) :
    ∃ t, Compiled.Cursor sendCode origin t 0x9b ∧
      gpr t = setReg (gpr s) 6 0x748 := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x9b
    (mov_r32_imm32_effect_step 0x100000096 0xbe (by decide) 0x748)
    (mov_r32_imm32_effect_exact 0x100000096 0xbe (by decide) 0x748)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem ata0 (h : Compiled.Cursor sendCode origin s 0xa0) :
    ∃ t, Compiled.Cursor sendCode origin t 0xa2 ∧
      gpr t = gpr s ∧
      cond t 4 = (dword s 0 == 0) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0xa2
    (test_r32_r32_effect_step 0x1000000a0 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x1000000a0 0xc0 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have z : (CoreTransfer.status t).ZF = ((dword s 0 &&& dword s 0) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,z,BitVec.and_self]

theorem ata2 [DataModel σ] (h : Compiled.Cursor sendCode origin s 0xa2) :
    ∃ t, Compiled.Cursor sendCode origin t (if cond s 4 then 0x70 else 0xa4) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := Compiled.exec h (if cond s 4 then 0x70 else 0xa4)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000000a2) (jcc_rel8_effect_step 0x1000000a2 4 0xcc) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000000a2) (jcc_rel8_effect_exact 0x1000000a2 4 0xcc) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl
    (by change (if cond s 4 then pcAt 0x70 else pcAt 0xa4) = _
        cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem ata4 [DataModel σ] (h : Compiled.Cursor sendCode origin s 0xa4)
    (read : DataReadable s usedAddr 4) :
    ∃ t, Compiled.Cursor sendCode origin t 0xab ∧
      gpr t = setReg (gpr s) 14 ((memLoad s.external usedAddr 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0xab
    (mov_r32_m32_effect_step_data 0x1000000a4 0x44 (by decide) 6 (.rip 0x1f59) (by decide) (by decide) (by decide))
    (mov_r32_m32_effect_exact_data 0x1000000a4 0x44 (by decide) 6 (.rip 0x1f59) (by decide) (by decide) (by decide))
    ⟨h.rip,read⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 14) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 14,.rip]; simp; exact ne) rfl

theorem atab (h : Compiled.Cursor sendCode origin s 0xab) :
    ∃ t, Compiled.Cursor sendCode origin t 0xae ∧
      gpr t = setReg (gpr s) 3 ((dword s 3 - dword s 14).setWidth 64) ∧
      cond t 2 = decide ((dword s 3).toNat < (dword s 14).toNat) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0xae
    (sub_r32_r32_rex_effect_step 0x1000000ab 0x44 0xf3 (by decide) (by decide))
    (sub_r32_r32_rex_effect_exact 0x1000000ab 0x44 0xf3 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · refine written (t := t) (s := s) (d := 3) e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 3,.flags,.rip]; simp; exact ne) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 3) (dword s 14) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_2,f,Refine.cmpSpec_CF]

theorem atae [DataModel σ] (h : Compiled.Cursor sendCode origin s 0xae) :
    ∃ t, Compiled.Cursor sendCode origin t (if cond s 2 then 0x448 else 0xb4) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := Compiled.exec h (if cond s 2 then 0x448 else 0xb4)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000000ae) (jcc_rel32_effect_step 0x1000000ae 2 0x394) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000000ae) (jcc_rel32_effect_exact 0x1000000ae 2 0x394) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl
    (by change (if cond s 2 then pcAt 0x448 else pcAt 0xb4) = _
        cases cond s 2 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem atb4 (h : Compiled.Cursor sendCode origin s 0xb4) :
    ∃ t, Compiled.Cursor sendCode origin t 0xbb ∧
      gpr t = setReg (gpr s) 6 0x100306090 := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0xbb
    (lea_r64_effect_step 0x1000000b4 0x48 (by decide) 6 (.rip 0x305fd5) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x1000000b4 0x48 (by decide) 6 (.rip 0x305fd5) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem atbe (h : Compiled.Cursor sendCode origin s 0xbe) :
    ∃ t, Compiled.Cursor sendCode origin t 0xc1 ∧
      gpr t = setReg (gpr s) 0 (gpr s 6) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0xc1
    (mov_r64_r64_effect_step 0x1000000be 0x48 0xf0 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x1000000be 0x48 0xf0 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem atc1 (h : Compiled.Cursor sendCode origin s 0xc1) :
    ∃ t, Compiled.Cursor sendCode origin t 0xc4 ∧
      gpr t = setReg (gpr s) 0 (gpr s 0 + 1) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0xc4
    (inc_r64_effect_step 0x1000000c1 0x48 0xc0 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x1000000c1 0x48 0xc0 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem atc4 (h : Compiled.Cursor sendCode origin s 0xc4) :
    ∃ t, Compiled.Cursor sendCode origin t 0xc6 ∧
      gpr t = setReg (gpr s) 1 ((dword s 1 ^^^ dword s 1).setWidth 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0xc6
    (xor_r32_r32_effect_step 0x1000000c4 0xc9 (by decide))
    (xor_r32_r32_effect_exact 0x1000000c4 0xc9 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl

theorem atc6 (h : Compiled.Cursor sendCode origin s 0xc6) :
    ∃ t, Compiled.Cursor sendCode origin t 0xd0 ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0xd0
    (nop_m_effect_step 0x1000000c6 [0x66,0x2e] (by decide) (by decide) (.sib 0 (some 0) 0 (.d32 0x0)) (by decide) (by decide) (by decide))
    (nop_m_effect_exact 0x1000000c6 [0x66,0x2e] (by decide) (by decide) (.sib 0 (some 0) 0 (.d32 0x0)) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

end JobChannel.Controller
