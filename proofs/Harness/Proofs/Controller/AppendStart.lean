import Harness.Proofs.Controller.Image
import X86Proofs.Instructions.Branch.Triple
import X86Proofs.Instructions.Cmp.Generated.RR.Triple
import X86Proofs.Instructions.Lea.Triple
import X86Proofs.Instructions.Mov.Generated.RM.Triple
import X86Proofs.Instructions.Mov.Triple
import X86Proofs.Instructions.Sub.Generated.RR.Triple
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

theorem at461 (h : Compiled.Cursor appendCode origin s 0x461) :
    ∃ t, Compiled.Cursor appendCode origin t 0x464 ∧
      gpr t = setReg (gpr s) 5 (gpr s 4) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x464
    (mov_r64_r64_effect_step 0x100000461 0x48 0xe5 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100000461 0x48 0xe5 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 5) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 5,.rip]; simp; exact ne) rfl

theorem at464 (h : Compiled.Cursor appendCode origin s 0x464) :
    ∃ t, Compiled.Cursor appendCode origin t 0x466 ∧
      gpr t = setReg (gpr s) 2 ((dword s 6).setWidth 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x466
    (mov_r32_r32_effect_step 0x100000464 0xf2 (by decide))
    (mov_r32_r32_effect_exact 0x100000464 0xf2 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem at466 [DataModel σ] (h : Compiled.Cursor appendCode origin s 0x466)
    (read : DataReadable s 0x100002004 4) :
    ∃ t, Compiled.Cursor appendCode origin t 0x46c ∧
      gpr t = setReg (gpr s) 1 ((memLoad s.external 0x100002004 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x46c
    (mov_r32_m32_low_effect_step_data 0x100000466 1 (.rip 0x1b98) (by decide) (by decide) (by decide))
    (mov_r32_m32_low_effect_exact_data 0x100000466 1 (.rip 0x1b98) (by decide) (by decide) (by decide))
    ⟨h.rip,read⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem at46c (h : Compiled.Cursor appendCode origin s 0x46c) :
    ∃ t, Compiled.Cursor appendCode origin t 0x472 ∧
      gpr t = setReg (gpr s) 8 0x200000 := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x472
    (mov_r32_imm32_rex_effect_step 0x10000046c 0x41 0xb8 (by decide) (by decide) 0x200000)
    (mov_r32_imm32_rex_effect_exact 0x10000046c 0x41 0xb8 (by decide) (by decide) 0x200000)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 8) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 8,.rip]; simp; exact ne) rfl

theorem at472 (h : Compiled.Cursor appendCode origin s 0x472) :
    ∃ t, Compiled.Cursor appendCode origin t 0x475 ∧
      gpr t = setReg (gpr s) 8 (gpr s 8 - gpr s 1) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x475
    (sub_r64_r64_effect_step 0x100000472 0x49 0xc8 (by decide) (by decide))
    (sub_r64_r64_effect_exact 0x100000472 0x49 0xc8 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 8) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 8,.flags,.rip]; simp; exact ne) rfl

theorem at475 (h : Compiled.Cursor appendCode origin s 0x475) :
    ∃ t, Compiled.Cursor appendCode origin t 0x477 ∧
      gpr t = setReg (gpr s) 0 ((dword s 0 ^^^ dword s 0).setWidth 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x477
    (xor_r32_r32_effect_step 0x100000475 0xc0 (by decide))
    (xor_r32_r32_effect_exact 0x100000475 0xc0 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem at477 (h : Compiled.Cursor appendCode origin s 0x477) :
    ∃ t, Compiled.Cursor appendCode origin t 0x47a ∧
      gpr t = gpr s ∧
      cond t 2 = decide ((gpr s 8).toNat < (gpr s 2).toNat) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x47a
    (cmp_r64_r64_effect_step 0x100000477 0x49 0xd0 (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x100000477 0x49 0xd0 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (gpr s 8) (gpr s 2) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_2,f,Refine.cmpSpec_CF]

theorem at47a [DataModel σ] (h : Compiled.Cursor appendCode origin s 0x47a) :
    ∃ t, Compiled.Cursor appendCode origin t (if cond s 2 then 0x4b2 else 0x47c) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := Compiled.exec h (if cond s 2 then 0x4b2 else 0x47c)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000047a) (jcc_rel8_effect_step 0x10000047a 2 0x36) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000047a) (jcc_rel8_effect_exact 0x10000047a 2 0x36) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl
    (by change (if cond s 2 then pcAt 0x4b2 else pcAt 0x47c) = _
        cases cond s 2 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem at47c (h : Compiled.Cursor appendCode origin s 0x47c) :
    ∃ t, Compiled.Cursor appendCode origin t 0x47f ∧
      gpr t = gpr s ∧
      cond t 4 = (gpr s 7 == 0) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x47f
    (test_r64_r64_effect_step 0x10000047c 0x48 0xff (by decide) (by decide))
    (test_r64_r64_effect_exact 0x10000047c 0x48 0xff (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have z : (CoreTransfer.status t).ZF = ((gpr s 7 &&& gpr s 7) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,z,BitVec.and_self]

theorem at47f [DataModel σ] (h : Compiled.Cursor appendCode origin s 0x47f) :
    ∃ t, Compiled.Cursor appendCode origin t (if cond s 4 then 0x4a5 else 0x481) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := Compiled.exec h (if cond s 4 then 0x4a5 else 0x481)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000047f) (jcc_rel8_effect_step 0x10000047f 4 0x24) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000047f) (jcc_rel8_effect_exact 0x10000047f 4 0x24) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl
    (by change (if cond s 4 then pcAt 0x4a5 else pcAt 0x481) = _
        cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem at481 (h : Compiled.Cursor appendCode origin s 0x481) :
    ∃ t, Compiled.Cursor appendCode origin t 0x483 ∧
      gpr t = gpr s ∧
      cond t 4 = (dword s 6 == 0) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x483
    (test_r32_r32_effect_step 0x100000481 0xf6 (by decide))
    (test_r32_r32_effect_exact 0x100000481 0xf6 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have z : (CoreTransfer.status t).ZF = ((dword s 6 &&& dword s 6) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,z,BitVec.and_self]

theorem at483 [DataModel σ] (h : Compiled.Cursor appendCode origin s 0x483) :
    ∃ t, Compiled.Cursor appendCode origin t (if cond s 4 then 0x4a5 else 0x485) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := Compiled.exec h (if cond s 4 then 0x4a5 else 0x485)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000483) (jcc_rel8_effect_step 0x100000483 4 0x20) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000483) (jcc_rel8_effect_exact 0x100000483 4 0x20) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl
    (by change (if cond s 4 then pcAt 0x4a5 else pcAt 0x485) = _
        cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem at485 (h : Compiled.Cursor appendCode origin s 0x485) :
    ∃ t, Compiled.Cursor appendCode origin t 0x487 ∧
      gpr t = setReg (gpr s) 0 ((dword s 0 ^^^ dword s 0).setWidth 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x487
    (xor_r32_r32_effect_step 0x100000485 0xc0 (by decide))
    (xor_r32_r32_effect_exact 0x100000485 0xc0 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem at487 (h : Compiled.Cursor appendCode origin s 0x487) :
    ∃ t, Compiled.Cursor appendCode origin t 0x48e ∧
      gpr t = setReg (gpr s) 8 0x100002010 := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x48e
    (lea_r64_effect_step 0x100000487 0x4c (by decide) 0 (.rip 0x1b82) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100000487 0x4c (by decide) 0 (.rip 0x1b82) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 8) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 8,.rip]; simp; exact ne) rfl

end JobChannel.Controller
