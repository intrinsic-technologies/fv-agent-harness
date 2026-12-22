import Harness.Proofs.Controller.DriveCode
import X86Proofs.Instructions.Branch.Triple
import X86Proofs.Instructions.Cmp.Generated.RR.Triple
import X86Proofs.Instructions.Inc.Generated.R.Triple
import X86Proofs.Instructions.Lea.Triple
import X86Proofs.Instructions.Mov.Triple
import X86Proofs.Instructions.MovLoad.Triple
import X86Proofs.Instructions.Movzx.Generated.RM8.Triple
import X86Proofs.Instructions.NopMem.Triple
import X86Proofs.Instructions.Setcc.Generated.R8.Triple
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

theorem at203 (h : Compiled.Cursor dispatchCode origin s 0x203) :
    ∃ t, Compiled.Cursor dispatchCode origin t 0x205 ∧
      gpr t = gpr s ∧
      cond t 4 = (dword s 0 == 0) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x205
    (test_r32_r32_effect_step 0x100000203 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x100000203 0xc0 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have z : (CoreTransfer.status t).ZF = ((dword s 0 &&& dword s 0) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,z,BitVec.and_self]

theorem at205 [DataModel σ] (h : Compiled.Cursor dispatchCode origin s 0x205) :
    ∃ t, Compiled.Cursor dispatchCode origin t (if cond s 4 then 0x26f else 0x207) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := Compiled.exec h (if cond s 4 then 0x26f else 0x207)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000205) (jcc_rel8_effect_step 0x100000205 4 0x68) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000205) (jcc_rel8_effect_exact 0x100000205 4 0x68) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl
    (by change (if cond s 4 then pcAt 0x26f else pcAt 0x207) = _
        cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem at20b (h : Compiled.Cursor dispatchCode origin s 0x20b) :
    ∃ t, Compiled.Cursor dispatchCode origin t 0x212 ∧
      gpr t = setReg (gpr s) 7 (bump itemsAddr 16) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x212
    (lea_r64_effect_step 0x10000020b 0x48 (by decide) 7 (.rip 0x301e0e) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x10000020b 0x48 (by decide) 7 (.rip 0x301e0e) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem at212 (h : Compiled.Cursor dispatchCode origin s 0x212) :
    ∃ t, Compiled.Cursor dispatchCode origin t 0x215 ∧
      gpr t = setReg (gpr s) 15 ((dword s 15 ^^^ dword s 15).setWidth 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x215
    (xor_r32_r32_rex_effect_step 0x100000212 0x45 0xff (by decide) (by decide))
    (xor_r32_r32_rex_effect_exact 0x100000212 0x45 0xff (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 15) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 15,.flags,.rip]; simp; exact ne) rfl

theorem at215 (h : Compiled.Cursor dispatchCode origin s 0x215) :
    ∃ t, Compiled.Cursor dispatchCode origin t 0x220 ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x220
    (nop_m_effect_step 0x100000215 [0x66, 0x66, 0x2E] (by decide) (by decide) (.sib 0 (some 0) 0 (.d32 0x0)) (by decide) (by decide) (by decide))
    (nop_m_effect_exact 0x100000215 [0x66, 0x66, 0x2E] (by decide) (by decide) (.sib 0 (some 0) 0 (.d32 0x0)) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem at220 (h : Compiled.Cursor dispatchCode origin s 0x220) :
    ∃ t, Compiled.Cursor dispatchCode origin t 0x223 ∧
      gpr t = setReg (gpr s) 15 (gpr s 15 + 1) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x223
    (inc_r64_effect_step 0x100000220 0x49 0xc7 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x100000220 0x49 0xc7 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 15) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 15,.flags,.rip]; simp; exact ne) rfl

theorem at223 [DataModel σ] (h : Compiled.Cursor dispatchCode origin s 0x223)
    (read : DataReadable s (replyAddr) 1) :
    ∃ t, Compiled.Cursor dispatchCode origin t 0x22a ∧
      gpr t = setReg (gpr s) 0 ((memLoad s.external (replyAddr) 8).setWidth 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x22a
    (movzx_r32_m8_effect_step_data 0x100000223 0 (.rip 0x201de6) (by decide) (by decide) (by decide))
    (movzx_r32_m8_effect_exact_data 0x100000223 0 (.rip 0x201de6) (by decide) (by decide) (by decide))
    ⟨h.rip,read⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem at22a (h : Compiled.Cursor dispatchCode origin s 0x22a) :
    ∃ t, Compiled.Cursor dispatchCode origin t 0x22d ∧
      gpr t = gpr s ∧
      cond t 2 = decide ((gpr s 15).toNat < (gpr s 0).toNat) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x22d
    (cmp_r64_r64_effect_step 0x10000022a 0x49 0xc7 (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x10000022a 0x49 0xc7 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (gpr s 15) (gpr s 0) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_2,f,Refine.cmpSpec_CF]

theorem at22d (h : Compiled.Cursor dispatchCode origin s 0x22d) :
    ∃ t, Compiled.Cursor dispatchCode origin t 0x230 ∧
      gpr t = setReg (gpr s) 0 (mergeGPR 8 (if cond s 2 then 1 else 0) (gpr s 0)) ∧
      cond t 3 = cond s 3 := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x230
    (X86Proofs.Lift.StepEffect.atFlags fun c => (setcc_r8_effect_step 0x10000022d 2 0xc0 (by decide) (by decide) c))
    (X86Proofs.Lift.StepExact.atFlags fun c => (setcc_r8_effect_exact 0x10000022d 2 0xc0 (by decide) (by decide) c))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · refine written (t := t) (s := s) (d := 0) e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl
  · have f : CoreTransfer.status t = CoreTransfer.status s :=
      e.agrees.agree .flags (by change _ ∉ [Component.reg 0,.rip]; decide) rfl
    rw [CoreTransfer.cond,CoreTransfer.cond,f]

theorem at230 [DataModel σ] (h : Compiled.Cursor dispatchCode origin s 0x230) :
    ∃ t, Compiled.Cursor dispatchCode origin t (if cond s 3 then 0x27d else 0x232) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := Compiled.exec h (if cond s 3 then 0x27d else 0x232)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000230) (jcc_rel8_effect_step 0x100000230 3 0x4b) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000230) (jcc_rel8_effect_exact 0x100000230 3 0x4b) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl
    (by change (if cond s 3 then pcAt 0x27d else pcAt 0x232) = _
        cases cond s 3 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem at232 (h : Compiled.Cursor dispatchCode origin s 0x232) :
    ∃ t, Compiled.Cursor dispatchCode origin t 0x235 ∧
      gpr t = setReg (gpr s) 14 ((dword s 0).setWidth 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x235
    (mov_r32_r32_rex_effect_step 0x100000232 0x41 0xc6 (by decide) (by decide))
    (mov_r32_r32_rex_effect_exact 0x100000232 0x41 0xc6 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 14) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 14,.rip]; simp; exact ne) rfl

theorem at235 (h : Compiled.Cursor dispatchCode origin s 0x235) :
    ∃ t, Compiled.Cursor dispatchCode origin t 0x239 ∧
      gpr t = setReg (gpr s) 0 (gpr s 7 + 16) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x239
    (lea_r64_effect_step 0x100000235 0x48 (by decide) 0 (.base 7 (.d8 0x10)) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100000235 0x48 (by decide) 0 (.base 7 (.d8 0x10)) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem at23d (h : Compiled.Cursor dispatchCode origin s 0x23d) :
    ∃ t, Compiled.Cursor dispatchCode origin t 0x242 ∧
      gpr t = setReg (gpr s) 6 0x1 := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x242
    (mov_r32_imm32_effect_step 0x10000023d 0xbe (by decide) 0x1)
    (mov_r32_imm32_effect_exact 0x10000023d 0xbe (by decide) 0x1)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem at242 (h : Compiled.Cursor dispatchCode origin s 0x242) :
    ∃ t, Compiled.Cursor dispatchCode origin t 0x244 ∧
      gpr t = setReg (gpr s) 2 ((dword s 2 ^^^ dword s 2).setWidth 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x244
    (xor_r32_r32_effect_step 0x100000242 0xd2 (by decide))
    (xor_r32_r32_effect_exact 0x100000242 0xd2 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.flags,.rip]; simp; exact ne) rfl

theorem at249 [DataModel σ] (h : Compiled.Cursor dispatchCode origin s 0x249)
    (read : DataReadable s (gpr s 5 + (-48#64)) 8) :
    ∃ t, Compiled.Cursor dispatchCode origin t 0x24d ∧
      gpr t = setReg (gpr s) 7 (memLoad s.external (gpr s 5 + (-48#64)) 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x24d
    (mov_r64_m64_effect_step_data 0x100000249 0x48 (by decide) 7 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x100000249 0x48 (by decide) 7 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))
    ⟨h.rip,read⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem at24d (h : Compiled.Cursor dispatchCode origin s 0x24d) :
    ∃ t, Compiled.Cursor dispatchCode origin t 0x24f ∧
      gpr t = gpr s ∧
      cond t 5 = !(dword s 0 == 0) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x24f
    (test_r32_r32_effect_step 0x10000024d 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x10000024d 0xc0 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have z : (CoreTransfer.status t).ZF = ((dword s 0 &&& dword s 0) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_5,z,BitVec.and_self]

theorem at24f [DataModel σ] (h : Compiled.Cursor dispatchCode origin s 0x24f) :
    ∃ t, Compiled.Cursor dispatchCode origin t (if cond s 5 then 0x220 else 0x251) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := Compiled.exec h (if cond s 5 then 0x220 else 0x251)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000024f) (jcc_rel8_effect_step 0x10000024f 5 0xcf) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000024f) (jcc_rel8_effect_exact 0x10000024f 5 0xcf) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl
    (by change (if cond s 5 then pcAt 0x220 else pcAt 0x251) = _
        cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

end JobChannel.Controller
