import Harness.Proofs.Controller.DriveCode
import X86Proofs.Instructions.Branch.Triple
import X86Proofs.Instructions.Mov.Triple
import X86Proofs.Instructions.MovLoad.Triple
import X86Proofs.Instructions.Movzx.Generated.RM8.Triple
import X86Proofs.Instructions.Test.Generated.R8.Triple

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

theorem at251 [DataModel σ] (h : Compiled.Cursor dispatchCode origin s 0x251)
    (read : DataReadable s (gpr s 5 + (-52#64)) 4) :
    ∃ t, Compiled.Cursor dispatchCode origin t 0x255 ∧
      gpr t = setReg (gpr s) 15 ((memLoad s.external (gpr s 5 + (-52#64)) 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x255
    (mov_r32_m32_effect_step_data 0x100000251 0x44 (by decide) 7 (.base 5 (.d8 0xcc)) (by decide) (by decide) (by decide))
    (mov_r32_m32_effect_exact_data 0x100000251 0x44 (by decide) 7 (.base 5 (.d8 0xcc)) (by decide) (by decide) (by decide))
    ⟨h.rip,read⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 15) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 15,.rip]; simp; exact ne) rfl

theorem at255 (h : Compiled.Cursor dispatchCode origin s 0x255) :
    ∃ t, Compiled.Cursor dispatchCode origin t 0x258 ∧
      gpr t = setReg (gpr s) 0 ((dword s 14).setWidth 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x258
    (mov_r32_r32_rex_effect_step 0x100000255 0x44 0xf0 (by decide) (by decide))
    (mov_r32_r32_rex_effect_exact 0x100000255 0x44 0xf0 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem at258 (h : Compiled.Cursor dispatchCode origin s 0x258) :
    ∃ t, Compiled.Cursor dispatchCode origin t 0x25a ∧
      gpr t = gpr s ∧
      cond t 5 = !(octet s 0 == 0) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x25a
    (test_r8_r8_effect_step 0x100000258 0xc0 (by decide) (by decide) (by decide))
    (test_r8_r8_effect_exact 0x100000258 0xc0 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have z : (CoreTransfer.status t).ZF = ((octet s 0 &&& octet s 0) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_5,z,BitVec.and_self]

theorem at25a [DataModel σ] (h : Compiled.Cursor dispatchCode origin s 0x25a) :
    ∃ t, Compiled.Cursor dispatchCode origin t (if cond s 5 then 0x1b9 else 0x260) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := Compiled.exec h (if cond s 5 then 0x1b9 else 0x260)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000025a) (jcc_rel32_effect_step 0x10000025a 5 0xffffff59) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000025a) (jcc_rel32_effect_exact 0x10000025a 5 0xffffff59) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl
    (by change (if cond s 5 then pcAt 0x1b9 else pcAt 0x260) = _
        cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem at26f [DataModel σ] (h : Compiled.Cursor dispatchCode origin s 0x26f)
    (read : DataReadable s (gpr s 5 + (-48#64)) 1) :
    ∃ t, Compiled.Cursor dispatchCode origin t 0x273 ∧
      gpr t = setReg (gpr s) 0 ((memLoad s.external (gpr s 5 + (-48#64)) 8).setWidth 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x273
    (movzx_r32_m8_effect_step_data 0x10000026f 0 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))
    (movzx_r32_m8_effect_exact_data 0x10000026f 0 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))
    ⟨h.rip,read⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem at273 (h : Compiled.Cursor dispatchCode origin s 0x273) :
    ∃ t, Compiled.Cursor dispatchCode origin t 0x275 ∧
      gpr t = gpr s ∧
      cond t 5 = !(octet s 0 == 0) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x275
    (test_r8_r8_effect_step 0x100000273 0xc0 (by decide) (by decide) (by decide))
    (test_r8_r8_effect_exact 0x100000273 0xc0 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have z : (CoreTransfer.status t).ZF = ((octet s 0 &&& octet s 0) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_5,z,BitVec.and_self]

theorem at275 [DataModel σ] (h : Compiled.Cursor dispatchCode origin s 0x275) :
    ∃ t, Compiled.Cursor dispatchCode origin t (if cond s 5 then 0x1b9 else 0x27b) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := Compiled.exec h (if cond s 5 then 0x1b9 else 0x27b)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000275) (jcc_rel32_effect_step 0x100000275 5 0xffffff3e) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000275) (jcc_rel32_effect_exact 0x100000275 5 0xffffff3e) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl
    (by change (if cond s 5 then pcAt 0x1b9 else pcAt 0x27b) = _
        cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem at27d (h : Compiled.Cursor dispatchCode origin s 0x27d) :
    ∃ t, Compiled.Cursor dispatchCode origin t 0x280 ∧
      gpr t = setReg (gpr s) 13 ((dword s 12).setWidth 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x280
    (mov_r32_r32_rex_effect_step 0x10000027d 0x45 0xe5 (by decide) (by decide))
    (mov_r32_r32_rex_effect_exact 0x10000027d 0x45 0xe5 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 13) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 13,.rip]; simp; exact ne) rfl

theorem at280 [DataModel σ] (h : Compiled.Cursor dispatchCode origin s 0x280)
    (read : DataReadable s (gpr s 5 + (-52#64)) 4) :
    ∃ t, Compiled.Cursor dispatchCode origin t 0x284 ∧
      gpr t = setReg (gpr s) 15 ((memLoad s.external (gpr s 5 + (-52#64)) 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x284
    (mov_r32_m32_effect_step_data 0x100000280 0x44 (by decide) 7 (.base 5 (.d8 0xcc)) (by decide) (by decide) (by decide))
    (mov_r32_m32_effect_exact_data 0x100000280 0x44 (by decide) 7 (.base 5 (.d8 0xcc)) (by decide) (by decide) (by decide))
    ⟨h.rip,read⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 15) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 15,.rip]; simp; exact ne) rfl

theorem at284 (h : Compiled.Cursor dispatchCode origin s 0x284) :
    ∃ t, Compiled.Cursor dispatchCode origin t 0x286 ∧
      gpr t = gpr s ∧
      cond t 5 = !(octet s 0 == 0) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x286
    (test_r8_r8_effect_step 0x100000284 0xc0 (by decide) (by decide) (by decide))
    (test_r8_r8_effect_exact 0x100000284 0xc0 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have z : (CoreTransfer.status t).ZF = ((octet s 0 &&& octet s 0) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_5,z,BitVec.and_self]

theorem at286 [DataModel σ] (h : Compiled.Cursor dispatchCode origin s 0x286) :
    ∃ t, Compiled.Cursor dispatchCode origin t (if cond s 5 then 0x1b9 else 0x28c) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := Compiled.exec h (if cond s 5 then 0x1b9 else 0x28c)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000286) (jcc_rel32_effect_step 0x100000286 5 0xffffff2d) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000286) (jcc_rel32_effect_exact 0x100000286 5 0xffffff2d) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl
    (by change (if cond s 5 then pcAt 0x1b9 else pcAt 0x28c) = _
        cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

end JobChannel.Controller
