import Harness.Proofs.Controller.DriveCode
import X86Proofs.Instructions.Branch.Triple
import X86Proofs.Instructions.Add.Generated.Imm8.Triple
import X86Proofs.Instructions.Mov.Triple
import X86Proofs.Instructions.Test.Generated.R8.Triple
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

theorem at70 (h : Compiled.Cursor prefixCode origin s 0x70) :
    ∃ t, Compiled.Cursor prefixCode origin t 0x73 ∧
      gpr t = setReg (gpr s) 15 ((dword s 15 ^^^ dword s 15).setWidth 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x73
    (xor_r32_r32_rex_effect_step 0x100000070 0x45 0xff (by decide) (by decide))
    (xor_r32_r32_rex_effect_exact 0x100000070 0x45 0xff (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 15) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 15,.flags,.rip]; simp; exact ne) rfl

theorem at73 (h : Compiled.Cursor prefixCode origin s 0x73) :
    ∃ t, Compiled.Cursor prefixCode origin t 0x79 ∧
      gpr t = setReg (gpr s) 13 0x3 := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x79
    (mov_r32_imm32_rex_effect_step 0x100000073 0x41 0xbd (by decide) (by decide) 0x3)
    (mov_r32_imm32_rex_effect_exact 0x100000073 0x41 0xbd (by decide) (by decide) 0x3)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 13) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 13,.rip]; simp; exact ne) rfl

theorem at79 (h : Compiled.Cursor prefixCode origin s 0x79) :
    ∃ t, Compiled.Cursor prefixCode origin t 0x7c ∧
      gpr t = setReg (gpr s) 3 ((dword s 3 + 0xfffffffb).setWidth 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x7c
    (add_r32_imm8_effect_step 0x100000079 0xc3 0xfb (by decide) (by decide))
    (add_r32_imm8_effect_exact 0x100000079 0xc3 0xfb (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 3) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 3,.flags,.rip]; simp; exact ne) rfl

theorem at7c (h : Compiled.Cursor prefixCode origin s 0x7c) :
    ∃ t, Compiled.Cursor prefixCode origin t 0x7f ∧
      gpr t = setReg (gpr s) 12 ((dword s 13).setWidth 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x7f
    (mov_r32_r32_rex_effect_step 0x10000007c 0x45 0xec (by decide) (by decide))
    (mov_r32_r32_rex_effect_exact 0x10000007c 0x45 0xec (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 12) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 12,.rip]; simp; exact ne) rfl

theorem at7f (h : Compiled.Cursor prefixCode origin s 0x7f) :
    ∃ t, Compiled.Cursor prefixCode origin t 0x82 ∧
      gpr t = gpr s ∧
      cond t 4 = (octet s 15 == 0) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x82
    (test_r8_r8_rex_effect_step 0x10000007f 0x45 0xff (by decide) (by decide))
    (test_r8_r8_rex_effect_exact 0x10000007f 0x45 0xff (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have z : (CoreTransfer.status t).ZF = ((octet s 15 &&& octet s 15) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,z,BitVec.and_self]

theorem at82 [DataModel σ] (h : Compiled.Cursor prefixCode origin s 0x82) :
    ∃ t, Compiled.Cursor prefixCode origin t (if cond s 4 then 0x44e else 0x88) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := Compiled.exec h (if cond s 4 then 0x44e else 0x88)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000082) (jcc_rel32_effect_step 0x100000082 4 0x3c6) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000082) (jcc_rel32_effect_exact 0x100000082 4 0x3c6) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl
    (by change (if cond s 4 then pcAt 0x44e else pcAt 0x88) = _
        cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

end JobChannel.Controller
