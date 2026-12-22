import Harness.Proofs.Controller.ParseCode
import X86Proofs.Instructions.Add.Generated.RR.Triple
import X86Proofs.Instructions.Branch.Triple
import X86Proofs.Instructions.Cmp.Generated.M8Imm8.Triple
import X86Proofs.Instructions.Cmp.Generated.M8R8.Triple
import X86Proofs.Instructions.Lea.Triple
import X86Proofs.Instructions.Mov.Triple
import X86Proofs.Instructions.MovLoad.Triple
import X86Proofs.Instructions.NopMem.Triple
import X86Proofs.Instructions.Shl.Generated.R.Triple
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

theorem at699 (h : Compiled.Cursor parseCode origin s 0x699) :
    ∃ t, Compiled.Cursor parseCode origin t 0x69c ∧
      gpr t = setReg (gpr s) 2 (gpr s 11) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x69c
    (mov_r64_r64_effect_step 0x100000699 0x4c 0xda (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100000699 0x4c 0xda (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem at69c (h : Compiled.Cursor parseCode origin s 0x69c) :
    ∃ t, Compiled.Cursor parseCode origin t 0x6a0 ∧
      gpr t = setReg (gpr s) 2 (gpr s 2 <<< 6) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x6a0
    (shl_r64_imm8_effect_step 0x10000069c 0x48 0xe2 0x6 (by decide) (by decide) (by decide))
    (shl_r64_imm8_effect_exact 0x10000069c 0x48 0xe2 0x6 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.flags,.rip]; simp; exact ne) rfl

theorem at6a0 (h : Compiled.Cursor parseCode origin s 0x6a0) :
    ∃ t, Compiled.Cursor parseCode origin t 0x6a3 ∧
      gpr t = setReg (gpr s) 2 (gpr s 2 + gpr s 11) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x6a3
    (add_r64_r64_effect_step 0x1000006a0 0x4c 0xda (by decide) (by decide))
    (add_r64_r64_effect_exact 0x1000006a0 0x4c 0xda (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.flags,.rip]; simp; exact ne) rfl

theorem at6a3 (h : Compiled.Cursor parseCode origin s 0x6a3) :
    ∃ t, Compiled.Cursor parseCode origin t 0x6aa ∧
      gpr t = setReg (gpr s) 8 idsAddr := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x6aa
    (lea_r64_effect_step 0x1000006a3 0x4c (by decide) 0 (.rip 0x3059f6) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x1000006a3 0x4c (by decide) 0 (.rip 0x3059f6) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 8) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 8,.rip]; simp; exact ne) rfl

theorem at6aa [DataModel σ] (h : Compiled.Cursor parseCode origin s 0x6aa)
    (read : DataReadable s (gpr s 5 + (-56#64)) 8) :
    ∃ t, Compiled.Cursor parseCode origin t 0x6ae ∧
      gpr t = setReg (gpr s) 12 (memLoad s.external (gpr s 5 + (-56#64)) 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x6ae
    (mov_r64_m64_effect_step_data 0x1000006aa 0x4c (by decide) 4 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x1000006aa 0x4c (by decide) 4 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))
    ⟨h.rip,read⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 12) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 12,.rip]; simp; exact ne) rfl

theorem at6ae [DataModel σ] (h : Compiled.Cursor parseCode origin s 0x6ae)
    (read : DataReadable s (gpr s 8 + (gpr s 2 <<< 0) + 0) 1) :
    ∃ t, Compiled.Cursor parseCode origin t 0x6b2 ∧
      gpr t = gpr s ∧
      cond t 5 = !((memLoad s.external (gpr s 8 + (gpr s 2 <<< 0) + 0) 8) == (octet s 12)) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x6b2
    (cmp_m8_r8_rex_effect_step_data 0x1000006ae 0x45 (by decide) 4 (.sib 8 (some 2) 0 .none) (by decide) (by decide) (by decide))
    (cmp_m8_r8_rex_effect_exact_data 0x1000006ae 0x45 (by decide) 4 (.sib 8 (some 2) 0 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,read⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (memLoad s.external (gpr s 8 + (gpr s 2 <<< 0) + 0) 8) (octet s 12) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

theorem at6b2 [DataModel σ] (h : Compiled.Cursor parseCode origin s 0x6b2) :
    ∃ t, Compiled.Cursor parseCode origin t (if cond s 5 then 0x688 else 0x6b4) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := Compiled.exec h (if cond s 5 then 0x688 else 0x6b4)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000006b2) (jcc_rel8_effect_step 0x1000006b2 5 0xd4) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000006b2) (jcc_rel8_effect_exact 0x1000006b2 5 0xd4) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl
    (by change (if cond s 5 then pcAt 0x688 else pcAt 0x6b4) = _
        cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem at6b4 [DataModel σ] (h : Compiled.Cursor parseCode origin s 0x6b4)
    (read : DataReadable s (gpr s 5 + (-56#64)) 1) :
    ∃ t, Compiled.Cursor parseCode origin t 0x6b8 ∧
      gpr t = gpr s ∧
      cond t 4 = ((memLoad s.external (gpr s 5 + (-56#64)) 8) == 0x0) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x6b8
    (cmp_m8_imm8_effect_step_data 0x1000006b4 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide) 0x0)
    (cmp_m8_imm8_effect_exact_data 0x1000006b4 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide) 0x0)
    ⟨h.rip,read⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (memLoad s.external (gpr s 5 + (-56#64)) 8) 0x0 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF]

theorem at6b8 [DataModel σ] (h : Compiled.Cursor parseCode origin s 0x6b8) :
    ∃ t, Compiled.Cursor parseCode origin t (if cond s 4 then 0x682 else 0x6ba) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := Compiled.exec h (if cond s 4 then 0x682 else 0x6ba)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000006b8) (jcc_rel8_effect_step 0x1000006b8 4 0xc8) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000006b8) (jcc_rel8_effect_exact 0x1000006b8 4 0xc8) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl
    (by change (if cond s 4 then pcAt 0x682 else pcAt 0x6ba) = _
        cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem at6ba (h : Compiled.Cursor parseCode origin s 0x6ba) :
    ∃ t, Compiled.Cursor parseCode origin t 0x6bc ∧
      gpr t = setReg (gpr s) 2 ((dword s 2 ^^^ dword s 2).setWidth 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x6bc
    (xor_r32_r32_effect_step 0x1000006ba 0xd2 (by decide))
    (xor_r32_r32_effect_exact 0x1000006ba 0xd2 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.flags,.rip]; simp; exact ne) rfl

theorem at6bc (h : Compiled.Cursor parseCode origin s 0x6bc) :
    ∃ t, Compiled.Cursor parseCode origin t 0x6c0 ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x6c0
    (nop_m_effect_step 0x1000006bc [] (by decide) (by decide) (.base 0 (.d8 0x0)) (by decide) (by decide) (by decide))
    (nop_m_effect_exact 0x1000006bc [] (by decide) (by decide) (.base 0 (.d8 0x0)) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

end JobChannel.Controller
