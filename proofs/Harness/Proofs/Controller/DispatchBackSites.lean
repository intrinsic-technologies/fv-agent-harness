import Harness.Proofs.Controller.DriveCode
import X86Proofs.Instructions.Branch.Triple
import X86Proofs.Instructions.Cmov.Generated.RR.Triple
import X86Proofs.Instructions.Mov.Triple
import X86Proofs.Instructions.NopMem.Triple
import X86Proofs.Instructions.Setcc.Generated.R8.Triple
import X86Proofs.Instructions.Test.Generated.R8.Triple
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

theorem at2ea (h : Compiled.Cursor dispatchCode origin s 0x2ea) :
    ∃ t, Compiled.Cursor dispatchCode origin t 0x2ec ∧
      gpr t = gpr s ∧
      cond t 5 = !(dword s 0 == 0) ∧ cond t 4 = (dword s 0 == 0) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x2ec
    (test_r32_r32_effect_step 0x1000002ea 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x1000002ea 0xc0 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have z : (CoreTransfer.status t).ZF = ((dword s 0 &&& dword s 0) == 0) := e.flags.2.2.2.1
    unfold CoreTransfer.cond; rw [condHolds_5,condHolds_4,z,BitVec.and_self]; exact ⟨rfl,rfl⟩

theorem at2ec (h : Compiled.Cursor dispatchCode origin s 0x2ec) :
    ∃ t, Compiled.Cursor dispatchCode origin t 0x2f0 ∧
      gpr t = setReg (gpr s) 15 (mergeGPR 8 (if cond s 5 then 1 else 0) (gpr s 15)) ∧
      cond t 4 = cond s 4 := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x2f0
    (X86Proofs.Lift.StepEffect.atFlags fun c => (setcc_r8_rex_effect_step 0x1000002ec 5 0x41 (by decide) 0xc7 (by decide) c))
    (X86Proofs.Lift.StepExact.atFlags fun c => (setcc_r8_rex_effect_exact 0x1000002ec 5 0x41 (by decide) 0xc7 (by decide) c))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · refine written (t := t) (s := s) (d := 15) e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 15,.rip]; simp; exact ne) rfl
  · have f : CoreTransfer.status t = CoreTransfer.status s :=
      e.agrees.agree .flags (by change _ ∉ [Component.reg 15,.rip]; decide) rfl
    rw [CoreTransfer.cond,CoreTransfer.cond,f]

theorem at2f0 (h : Compiled.Cursor dispatchCode origin s 0x2f0) :
    ∃ t, Compiled.Cursor dispatchCode origin t 0x2f5 ∧
      gpr t = setReg (gpr s) 0 0x3 := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x2f5
    (mov_r32_imm32_effect_step 0x1000002f0 0xb8 (by decide) 0x3)
    (mov_r32_imm32_effect_exact 0x1000002f0 0xb8 (by decide) 0x3)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem at2f5 (h : Compiled.Cursor dispatchCode origin s 0x2f5) :
    ∃ t, Compiled.Cursor dispatchCode origin t 0x2f9 ∧
      gpr t = setReg (gpr s) 13 ((if cond s 4 then dword s 0 else dword s 13).setWidth 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x2f9
    (X86Proofs.Lift.StepEffect.atFlags fun c => (cmov_r32_r32_rex_effect_step 0x1000002f5 4 0x44 (by decide) 0xe8 (by decide) c))
    (X86Proofs.Lift.StepExact.atFlags fun c => (cmov_r32_r32_rex_effect_exact 0x1000002f5 4 0x44 (by decide) 0xe8 (by decide) c))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 13) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 13,.rip]; simp; exact ne) rfl

theorem at2f9 (h : Compiled.Cursor dispatchCode origin s 0x2f9) :
    ∃ t, Compiled.Cursor dispatchCode origin t 0x2fc ∧
      gpr t = setReg (gpr s) 2 ((dword s 13).setWidth 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x2fc
    (mov_r32_r32_rex_effect_step 0x1000002f9 0x44 0xea (by decide) (by decide))
    (mov_r32_r32_rex_effect_exact 0x1000002f9 0x44 0xea (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem at2fc (h : Compiled.Cursor dispatchCode origin s 0x2fc) :
    ∃ t, Compiled.Cursor dispatchCode origin t 0x2ff ∧
      gpr t = gpr s ∧
      cond t 5 = !(octet s 15 == 0) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x2ff
    (test_r8_r8_rex_effect_step 0x1000002fc 0x45 0xff (by decide) (by decide))
    (test_r8_r8_rex_effect_exact 0x1000002fc 0x45 0xff (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have z : (CoreTransfer.status t).ZF = ((octet s 15 &&& octet s 15) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_5,z,BitVec.and_self]

theorem at2ff [DataModel σ] (h : Compiled.Cursor dispatchCode origin s 0x2ff) :
    ∃ t, Compiled.Cursor dispatchCode origin t (if cond s 5 then 0x3f5 else 0x305) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := Compiled.exec h (if cond s 5 then 0x3f5 else 0x305)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000002ff) (jcc_rel32_effect_step 0x1000002ff 5 0xf0) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000002ff) (jcc_rel32_effect_exact 0x1000002ff 5 0xf0) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl
    (by change (if cond s 5 then pcAt 0x3f5 else pcAt 0x305) = _
        cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

end JobChannel.Controller
