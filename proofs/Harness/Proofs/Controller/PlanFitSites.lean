import Harness.Proofs.Controller.DriveCode
import X86Proofs.Instructions.Add.Generated.AccImm32.Triple
import X86Proofs.Instructions.Branch.Triple
import X86Proofs.Instructions.Cmp.Generated.AccImm32.Triple
import X86Proofs.Instructions.Cmp.Generated.M8Imm8.Triple
import X86Proofs.Instructions.Mov.Generated.RM.Triple
import X86Proofs.Instructions.NopMem.Triple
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

theorem at28c [DataModel σ] (h : Compiled.Cursor dispatchCode origin s 0x28c)
    (read : DataReadable s (usedAddr) 4) :
    ∃ t, Compiled.Cursor dispatchCode origin t 0x292 ∧
      gpr t = setReg (gpr s) 0 ((memLoad s.external (usedAddr) 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x292
    (mov_r32_m32_low_effect_step_data 0x10000028c 0 (.rip 0x1d72) (by decide) (by decide) (by decide))
    (mov_r32_m32_low_effect_exact_data 0x10000028c 0 (.rip 0x1d72) (by decide) (by decide) (by decide))
    ⟨h.rip,read⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem at292 (h : Compiled.Cursor dispatchCode origin s 0x292) :
    ∃ t, Compiled.Cursor dispatchCode origin t 0x298 ∧
      gpr t = setReg (gpr s) 0 (gpr s 0 + (-0x1ff8b9#64)) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x298
    (add_rax_imm32_effect_step 0x100000292 0x48 0xffe00747 (by decide))
    (add_rax_imm32_effect_exact 0x100000292 0x48 0xffe00747 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem at298 (h : Compiled.Cursor dispatchCode origin s 0x298) :
    ∃ t, Compiled.Cursor dispatchCode origin t 0x29e ∧
      gpr t = gpr s ∧
      cond t 2 = decide ((gpr s 0).toNat < 0x748) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x29e
    (cmp_rax_imm32_effect_step 0x100000298 0x48 0x748 (by decide))
    (cmp_rax_imm32_effect_exact 0x100000298 0x48 0x748 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (gpr s 0) 0x748 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_2,f,Refine.cmpSpec_CF]
    rfl

theorem at29e [DataModel σ] (h : Compiled.Cursor dispatchCode origin s 0x29e) :
    ∃ t, Compiled.Cursor dispatchCode origin t (if cond s 2 then 0x70 else 0x2a4) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := Compiled.exec h (if cond s 2 then 0x70 else 0x2a4)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000029e) (jcc_rel32_effect_step 0x10000029e 2 0xfffffdcc) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000029e) (jcc_rel32_effect_exact 0x10000029e 2 0xfffffdcc) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl
    (by change (if cond s 2 then pcAt 0x70 else pcAt 0x2a4) = _
        cases cond s 2 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem at2ab [DataModel σ] (h : Compiled.Cursor dispatchCode origin s 0x2ab)
    (read : DataReadable s (replyAddr) 1) :
    ∃ t, Compiled.Cursor dispatchCode origin t 0x2b2 ∧
      gpr t = gpr s ∧
      cond t 4 = ((memLoad s.external (replyAddr) 8) == 0x0) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x2b2
    (cmp_m8_imm8_effect_step_data 0x1000002ab (.rip 0x201d5e) (by decide) (by decide) (by decide) 0x0)
    (cmp_m8_imm8_effect_exact_data 0x1000002ab (.rip 0x201d5e) (by decide) (by decide) (by decide) 0x0)
    ⟨h.rip,read⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (memLoad s.external (replyAddr) 8) 0x0 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF]

theorem at2b2 [DataModel σ] (h : Compiled.Cursor dispatchCode origin s 0x2b2) :
    ∃ t, Compiled.Cursor dispatchCode origin t (if cond s 4 then 0x440 else 0x2b8) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := Compiled.exec h (if cond s 4 then 0x440 else 0x2b8)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000002b2) (jcc_rel32_effect_step 0x1000002b2 4 0x188) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000002b2) (jcc_rel32_effect_exact 0x1000002b2 4 0x188) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl
    (by change (if cond s 4 then pcAt 0x440 else pcAt 0x2b8) = _
        cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem at2b8 (h : Compiled.Cursor dispatchCode origin s 0x2b8) :
    ∃ t, Compiled.Cursor dispatchCode origin t 0x2bb ∧
      gpr t = setReg (gpr s) 14 ((dword s 14 ^^^ dword s 14).setWidth 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x2bb
    (xor_r32_r32_rex_effect_step 0x1000002b8 0x45 0xf6 (by decide) (by decide))
    (xor_r32_r32_rex_effect_exact 0x1000002b8 0x45 0xf6 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 14) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 14,.flags,.rip]; simp; exact ne) rfl

theorem at2bb (h : Compiled.Cursor dispatchCode origin s 0x2bb) :
    ∃ t, Compiled.Cursor dispatchCode origin t 0x2c0 ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x2c0
    (nop_m_effect_step 0x1000002bb [] (by decide) (by decide) (.sib 0 (some 0) 0 (.d8 0x0)) (by decide) (by decide) (by decide))
    (nop_m_effect_exact 0x1000002bb [] (by decide) (by decide) (.sib 0 (some 0) 0 (.d8 0x0)) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

end JobChannel.Controller
