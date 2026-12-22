import Harness.Proofs.Controller.DriveCode
import X86Proofs.Instructions.Add.Generated.RR.Triple
import X86Proofs.Instructions.Branch.Triple
import X86Proofs.Instructions.Lea.Triple
import X86Proofs.Instructions.Mov.Triple
import X86Proofs.Instructions.MovLoad.Triple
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

theorem at344 (h : Compiled.Cursor dispatchCode origin s 0x344) :
    ∃ t, Compiled.Cursor dispatchCode origin t 0x349 ∧
      gpr t = setReg (gpr s) 7 0x3 := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x349
    (mov_r32_imm32_effect_step 0x100000344 0xbf (by decide) 0x3)
    (mov_r32_imm32_effect_exact 0x100000344 0xbf (by decide) 0x3)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem at349 (h : Compiled.Cursor dispatchCode origin s 0x349) :
    ∃ t, Compiled.Cursor dispatchCode origin t 0x350 ∧
      gpr t = setReg (gpr s) 6 headerAddr := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x350
    (lea_r64_effect_step 0x100000349 0x48 (by decide) 6 (.rip 0x305d40) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100000349 0x48 (by decide) 6 (.rip 0x305d40) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem at350 (h : Compiled.Cursor dispatchCode origin s 0x350) :
    ∃ t, Compiled.Cursor dispatchCode origin t 0x355 ∧
      gpr t = setReg (gpr s) 2 0x5 := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x355
    (mov_r32_imm32_effect_step 0x100000350 0xba (by decide) 0x5)
    (mov_r32_imm32_effect_exact 0x100000350 0xba (by decide) 0x5)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem at35a (h : Compiled.Cursor dispatchCode origin s 0x35a) :
    ∃ t, Compiled.Cursor dispatchCode origin t 0x35c ∧
      gpr t = setReg (gpr s) 1 ((dword s 0).setWidth 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x35c
    (mov_r32_r32_effect_step 0x10000035a 0xc1 (by decide))
    (mov_r32_r32_effect_exact 0x10000035a 0xc1 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem at35c (h : Compiled.Cursor dispatchCode origin s 0x35c) :
    ∃ t, Compiled.Cursor dispatchCode origin t 0x361 ∧
      gpr t = setReg (gpr s) 2 0x2 := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x361
    (mov_r32_imm32_effect_step 0x10000035c 0xba (by decide) 0x2)
    (mov_r32_imm32_effect_exact 0x10000035c 0xba (by decide) 0x2)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem at361 (h : Compiled.Cursor dispatchCode origin s 0x361) :
    ∃ t, Compiled.Cursor dispatchCode origin t 0x366 ∧
      gpr t = setReg (gpr s) 0 0x2 := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x366
    (mov_r32_imm32_effect_step 0x100000361 0xb8 (by decide) 0x2)
    (mov_r32_imm32_effect_exact 0x100000361 0xb8 (by decide) 0x2)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem at366 (h : Compiled.Cursor dispatchCode origin s 0x366) :
    ∃ t, Compiled.Cursor dispatchCode origin t 0x368 ∧
      gpr t = gpr s ∧
      cond t 5 = !(dword s 1 == 0) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x368
    (test_r32_r32_effect_step 0x100000366 0xc9 (by decide))
    (test_r32_r32_effect_exact 0x100000366 0xc9 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have z : (CoreTransfer.status t).ZF = ((dword s 1 &&& dword s 1) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_5,z,BitVec.and_self]

theorem at368 [DataModel σ] (h : Compiled.Cursor dispatchCode origin s 0x368) :
    ∃ t, Compiled.Cursor dispatchCode origin t (if cond s 5 then 0x38a else 0x36a) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := Compiled.exec h (if cond s 5 then 0x38a else 0x36a)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000368) (jcc_rel8_effect_step 0x100000368 5 0x20) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000368) (jcc_rel8_effect_exact 0x100000368 5 0x20) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl
    (by change (if cond s 5 then pcAt 0x38a else pcAt 0x36a) = _
        cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem at36a (h : Compiled.Cursor dispatchCode origin s 0x36a) :
    ∃ t, Compiled.Cursor dispatchCode origin t 0x371 ∧
      gpr t = setReg (gpr s) 0 replyAddr := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x371
    (lea_r64_effect_step 0x10000036a 0x48 (by decide) 0 (.rip 0x201c9f) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x10000036a 0x48 (by decide) 0 (.rip 0x201c9f) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem at371 [DataModel σ] (h : Compiled.Cursor dispatchCode origin s 0x371)
    (read : DataReadable s (gpr s 5 + (-48#64)) 8) :
    ∃ t, Compiled.Cursor dispatchCode origin t 0x375 ∧
      gpr t = setReg (gpr s) 6 (memLoad s.external (gpr s 5 + (-48#64)) 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x375
    (mov_r64_m64_effect_step_data 0x100000371 0x48 (by decide) 6 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x100000371 0x48 (by decide) 6 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))
    ⟨h.rip,read⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem at375 (h : Compiled.Cursor dispatchCode origin s 0x375) :
    ∃ t, Compiled.Cursor dispatchCode origin t 0x378 ∧
      gpr t = setReg (gpr s) 6 (gpr s 6 + gpr s 0) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x378
    (add_r64_r64_effect_step 0x100000375 0x48 0xc6 (by decide) (by decide))
    (add_r64_r64_effect_exact 0x100000375 0x48 0xc6 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.flags,.rip]; simp; exact ne) rfl

theorem at378 (h : Compiled.Cursor dispatchCode origin s 0x378) :
    ∃ t, Compiled.Cursor dispatchCode origin t 0x37d ∧
      gpr t = setReg (gpr s) 7 0x3 := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x37d
    (mov_r32_imm32_effect_step 0x100000378 0xbf (by decide) 0x3)
    (mov_r32_imm32_effect_exact 0x100000378 0xbf (by decide) 0x3)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem at37d (h : Compiled.Cursor dispatchCode origin s 0x37d) :
    ∃ t, Compiled.Cursor dispatchCode origin t 0x380 ∧
      gpr t = setReg (gpr s) 2 ((dword s 15).setWidth 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x380
    (mov_r32_r32_rex_effect_step 0x10000037d 0x44 0xfa (by decide) (by decide))
    (mov_r32_r32_rex_effect_exact 0x10000037d 0x44 0xfa (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem at385 (h : Compiled.Cursor dispatchCode origin s 0x385) :
    ∃ t, Compiled.Cursor dispatchCode origin t 0x38a ∧
      gpr t = setReg (gpr s) 2 0x2 := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x38a
    (mov_r32_imm32_effect_step 0x100000385 0xba (by decide) 0x2)
    (mov_r32_imm32_effect_exact 0x100000385 0xba (by decide) 0x2)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem at38a (h : Compiled.Cursor dispatchCode origin s 0x38a) :
    ∃ t, Compiled.Cursor dispatchCode origin t 0x38d ∧
      gpr t = setReg (gpr s) 15 ((dword s 15 ^^^ dword s 15).setWidth 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x38d
    (xor_r32_r32_rex_effect_step 0x10000038a 0x45 0xff (by decide) (by decide))
    (xor_r32_r32_rex_effect_exact 0x10000038a 0x45 0xff (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 15) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 15,.flags,.rip]; simp; exact ne) rfl

end JobChannel.Controller
