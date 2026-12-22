import Harness.Proofs.Controller.ReplyCode
import X86Proofs.Instructions.Branch.Triple
import X86Proofs.Instructions.Lea.Triple
import X86Proofs.Instructions.Mov.Triple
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

theorem at183 (h : Compiled.Cursor inputMain origin s 0x183) :
    ∃ t, Compiled.Cursor inputMain origin t 0x186 ∧
      gpr t = setReg (gpr s) 13 ((dword s 15).setWidth 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x186
    (mov_r32_r32_rex_effect_step 0x100000183 0x45 0xfd (by decide) (by decide))
    (mov_r32_r32_rex_effect_exact 0x100000183 0x45 0xfd (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 13) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 13,.rip]; simp; exact ne) rfl

theorem at186 (h : Compiled.Cursor inputMain origin s 0x186) :
    ∃ t, Compiled.Cursor inputMain origin t 0x189 ∧
      gpr t = setReg (gpr s) 15 (gpr s 7) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x189
    (mov_r64_r64_effect_step 0x100000186 0x49 0xff (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100000186 0x49 0xff (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 15) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 15,.rip]; simp; exact ne) rfl

theorem at189 (h : Compiled.Cursor inputMain origin s 0x189) :
    ∃ t, Compiled.Cursor inputMain origin t 0x18b ∧
      gpr t = setReg (gpr s) 7 ((dword s 7 ^^^ dword s 7).setWidth 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x18b
    (xor_r32_r32_effect_step 0x100000189 0xff (by decide))
    (xor_r32_r32_effect_exact 0x100000189 0xff (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.flags,.rip]; simp; exact ne) rfl

theorem at18b (h : Compiled.Cursor inputMain origin s 0x18b) :
    ∃ t, Compiled.Cursor inputMain origin t 0x192 ∧
      gpr t = setReg (gpr s) 6 0x100202010 := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x192
    (lea_r64_effect_step 0x10000018b 0x48 (by decide) 6 (.rip 0x201e7e) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x10000018b 0x48 (by decide) 6 (.rip 0x201e7e) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem at192 (h : Compiled.Cursor inputMain origin s 0x192) :
    ∃ t, Compiled.Cursor inputMain origin t 0x195 ∧
      gpr t = setReg (gpr s) 2 ((dword s 15).setWidth 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x195
    (mov_r32_r32_rex_effect_step 0x100000192 0x44 0xfa (by decide) (by decide))
    (mov_r32_r32_rex_effect_exact 0x100000192 0x44 0xfa (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem at19a (h : Compiled.Cursor inputMain origin s 0x19a) :
    ∃ t, Compiled.Cursor inputMain origin t 0x19d ∧
      gpr t = setReg (gpr s) 7 (gpr s 15) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x19d
    (mov_r64_r64_effect_step 0x10000019a 0x4c 0xff (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x10000019a 0x4c 0xff (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem at19d (h : Compiled.Cursor inputMain origin s 0x19d) :
    ∃ t, Compiled.Cursor inputMain origin t 0x1a0 ∧
      gpr t = setReg (gpr s) 15 ((dword s 13).setWidth 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x1a0
    (mov_r32_r32_rex_effect_step 0x10000019d 0x45 0xef (by decide) (by decide))
    (mov_r32_r32_rex_effect_exact 0x10000019d 0x45 0xef (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 15) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 15,.rip]; simp; exact ne) rfl

theorem at1a0 (h : Compiled.Cursor inputMain origin s 0x1a0) :
    ∃ t, Compiled.Cursor inputMain origin t 0x1a3 ∧
      gpr t = setReg (gpr s) 13 ((dword s 0).setWidth 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x1a3
    (mov_r32_r32_rex_effect_step 0x1000001a0 0x41 0xc5 (by decide) (by decide))
    (mov_r32_r32_rex_effect_exact 0x1000001a0 0x41 0xc5 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 13) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 13,.rip]; simp; exact ne) rfl

theorem at1a3 (h : Compiled.Cursor inputMain origin s 0x1a3) :
    ∃ t, Compiled.Cursor inputMain origin t 0x1b0 ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x1b0
    (nop_m_effect_step 0x1000001a3 [0x66, 0x66, 0x66, 0x66, 0x2E] (by decide) (by decide) (.sib 0 (some 0) 0 (.d32 0x0)) (by decide) (by decide) (by decide))
    (nop_m_effect_exact 0x1000001a3 [0x66, 0x66, 0x66, 0x66, 0x2E] (by decide) (by decide) (.sib 0 (some 0) 0 (.d32 0x0)) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem at1b0 (h : Compiled.Cursor inputMain origin s 0x1b0) :
    ∃ t, Compiled.Cursor inputMain origin t 0x1b3 ∧
      gpr t = gpr s ∧
      cond t 4 = (dword s 13 == 0) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x1b3
    (test_r32_r32_rex_effect_step 0x1000001b0 0x45 0xed (by decide) (by decide))
    (test_r32_r32_rex_effect_exact 0x1000001b0 0x45 0xed (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have z : (CoreTransfer.status t).ZF = ((dword s 13 &&& dword s 13) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,z,BitVec.and_self]

theorem at1b7 [DataModel σ] (h : Compiled.Cursor inputMain origin s 0x1b7) :
    ∃ t, Compiled.Cursor inputMain origin t (if cond s 4 then 0x1c1 else 0x1b9) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := Compiled.exec h (if cond s 4 then 0x1c1 else 0x1b9)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000001b7) (jcc_rel8_effect_step 0x1000001b7 4 0x8) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000001b7) (jcc_rel8_effect_exact 0x1000001b7 4 0x8) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl
    (by change (if cond s 4 then pcAt 0x1c1 else pcAt 0x1b9) = _
        cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem at1b9 (h : Compiled.Cursor inputMain origin s 0x1b9) :
    ∃ t, Compiled.Cursor inputMain origin t 0x1bc ∧
      gpr t = setReg (gpr s) 15 ((dword s 15 ^^^ dword s 15).setWidth 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x1bc
    (xor_r32_r32_rex_effect_step 0x1000001b9 0x45 0xff (by decide) (by decide))
    (xor_r32_r32_rex_effect_exact 0x1000001b9 0x45 0xff (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 15) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 15,.flags,.rip]; simp; exact ne) rfl

theorem at1bc [DataModel σ] [StackModel σ] (h : Compiled.Cursor inputMain origin s 0x1bc) :
    ∃ t, Compiled.Cursor inputMain origin t 0x79 ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x79
    (jmp_rel32_effect_step_data 0x1000001bc 0xfffffeb8 (Nat.lt_of_lt_of_le (by decide) h.wide))
    (jmp_rel32_effect_exact_data 0x1000001bc 0xfffffeb8 (Nat.lt_of_lt_of_le (by decide) h.wide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

end JobChannel.Controller
