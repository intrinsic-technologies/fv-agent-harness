import Harness.Proofs.Controller.ReplyCode
import X86Proofs.Instructions.Branch.Triple
import X86Proofs.Instructions.Cmp.Generated.AccImm32.Triple
import X86Proofs.Instructions.Cmp.Generated.AccImm8.Triple
import X86Proofs.Instructions.Lea.Generated.RM.Triple
import X86Proofs.Instructions.Mov.Triple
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

theorem at164 (h : Compiled.Cursor inputMain origin s 0x164) :
    ∃ t, Compiled.Cursor inputMain origin t 0x166 ∧
      gpr t = gpr s ∧
      cond t 5 = !((octet s 0) == 0x12) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x166
    (cmp_al_imm8_effect_step 0x100000164 0x12)
    (cmp_al_imm8_effect_exact 0x100000164 0x12)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (octet s 0) 0x12 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

theorem at166 [DataModel σ] (h : Compiled.Cursor inputMain origin s 0x166) :
    ∃ t, Compiled.Cursor inputMain origin t (if cond s 5 then 0x16c else 0x168) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := Compiled.exec h (if cond s 5 then 0x16c else 0x168)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000166) (jcc_rel8_effect_step 0x100000166 5 0x4) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000166) (jcc_rel8_effect_exact 0x100000166 5 0x4) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl
    (by change (if cond s 5 then pcAt 0x16c else pcAt 0x168) = _
        cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem at168 (h : Compiled.Cursor inputMain origin s 0x168) :
    ∃ t, Compiled.Cursor inputMain origin t 0x16a ∧
      gpr t = gpr s ∧
      cond t 4 = (dword s 7 == 0) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x16a
    (test_r32_r32_effect_step 0x100000168 0xff (by decide))
    (test_r32_r32_effect_exact 0x100000168 0xff (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have z : (CoreTransfer.status t).ZF = ((dword s 7 &&& dword s 7) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,z,BitVec.and_self]

theorem at16a [DataModel σ] (h : Compiled.Cursor inputMain origin s 0x16a) :
    ∃ t, Compiled.Cursor inputMain origin t (if cond s 4 then 0x1b0 else 0x16c) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := Compiled.exec h (if cond s 4 then 0x1b0 else 0x16c)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000016a) (jcc_rel8_effect_step 0x10000016a 4 0x44) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000016a) (jcc_rel8_effect_exact 0x10000016a 4 0x44) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl
    (by change (if cond s 4 then pcAt 0x1b0 else pcAt 0x16c) = _
        cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem at16c (h : Compiled.Cursor inputMain origin s 0x16c) :
    ∃ t, Compiled.Cursor inputMain origin t 0x172 ∧
      gpr t = setReg (gpr s) 13 0x1 := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x172
    (mov_r32_imm32_rex_effect_step 0x10000016c 0x41 0xbd (by decide) (by decide) 0x1)
    (mov_r32_imm32_rex_effect_exact 0x10000016c 0x41 0xbd (by decide) (by decide) 0x1)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 13) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 13,.rip]; simp; exact ne) rfl

theorem at172 (h : Compiled.Cursor inputMain origin s 0x172) :
    ∃ t, Compiled.Cursor inputMain origin t 0x174 ∧
      gpr t = gpr s ∧
      cond t 5 = !((octet s 0) == 0x11) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x174
    (cmp_al_imm8_effect_step 0x100000172 0x11)
    (cmp_al_imm8_effect_exact 0x100000172 0x11)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (octet s 0) 0x11 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

theorem at174 [DataModel σ] (h : Compiled.Cursor inputMain origin s 0x174) :
    ∃ t, Compiled.Cursor inputMain origin t (if cond s 5 then 0x1b0 else 0x176) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := Compiled.exec h (if cond s 5 then 0x1b0 else 0x176)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000174) (jcc_rel8_effect_step 0x100000174 5 0x3a) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000174) (jcc_rel8_effect_exact 0x100000174 5 0x3a) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl
    (by change (if cond s 5 then pcAt 0x1b0 else pcAt 0x176) = _
        cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem at176 (h : Compiled.Cursor inputMain origin s 0x176) :
    ∃ t, Compiled.Cursor inputMain origin t 0x17c ∧
      gpr t = setReg (gpr s) 0 (((gpr s 7 + (-0x100001#64)).setWidth 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x17c
    (lea_r32_effect_step 0x100000176 0 (.base 7 (.d32 0xffefffff)) (by decide) (by decide) (by decide))
    (lea_r32_effect_exact 0x100000176 0 (.base 7 (.d32 0xffefffff)) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem at17c (h : Compiled.Cursor inputMain origin s 0x17c) :
    ∃ t, Compiled.Cursor inputMain origin t 0x181 ∧
      gpr t = gpr s ∧
      cond t 2 = decide ((dword s 0).toNat < 0xfff00000) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x181
    (cmp_eax_imm32_effect_step 0x10000017c 0xfff00000)
    (cmp_eax_imm32_effect_exact 0x10000017c 0xfff00000)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 0) 0xfff00000 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_2,f,Refine.cmpSpec_CF]
    rfl

theorem at181 [DataModel σ] (h : Compiled.Cursor inputMain origin s 0x181) :
    ∃ t, Compiled.Cursor inputMain origin t (if cond s 2 then 0x1b0 else 0x183) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := Compiled.exec h (if cond s 2 then 0x1b0 else 0x183)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000181) (jcc_rel8_effect_step 0x100000181 2 0x2d) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000181) (jcc_rel8_effect_exact 0x100000181 2 0x2d) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl
    (by change (if cond s 2 then pcAt 0x1b0 else pcAt 0x183) = _
        cases cond s 2 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

end JobChannel.Controller
