import Harness.Proofs.Tools.ElfBytes
import Harness.Proofs.Broker.Push
import Harness.Proofs.Broker.Context
import Harness.Proofs.Broker.PutBlock
import Harness.Proofs.Broker.DigitPosition
import Harness.Spec.Controller.UtfDecode
import Harness.Proofs.Controller.ReplyFields

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

namespace JobChannel.HTTPS.Agent.ToolsElf
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer

open JobChannel.Controller (word natWord natWord32 widen32 shrink32 ReplyHead)
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u origin : X86.State σ}

private theorem ate4 [DataModel σ] (h : Cursor inputCode origin s 0xe4)
    (read : DataReadable s (gpr s 5 + (-0x2d#64)) 1) :
    ∃ t, Cursor inputCode origin t 0xe8 ∧
      gpr t = gpr s ∧
      cond t 7 = !decide ((memLoad s.external (gpr s 5 + (-0x2d#64)) 8).toNat ≤ 0x6) := by
  obtain ⟨t,go,e⟩ := exec h 0xe8
    (cmp_m8_imm8_effect_step_data 0x1000000e4 (.base 5 (.d8 0xd3)) (by decide) (by decide) (by decide) 0x6)
    (cmp_m8_imm8_effect_exact_data 0x1000000e4 (.base 5 (.d8 0xd3)) (by decide) (by decide) (by decide) 0x6)
    ⟨h.rip,read⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (memLoad s.external (gpr s 5 + (-0x2d#64)) 8) 0x6 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_7,f,Refine.cmpSpec_CF,cmpSpec_ZF,Refine.toNat_lt_or_beq]
    rfl

private theorem ate8 [DataModel σ] (h : Cursor inputCode origin s 0xe8) :
    ∃ t, Cursor inputCode origin t (if cond s 7 then 0x50 else 0xee) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := exec h (if cond s 7 then 0x50 else 0xee)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000000e8) (jcc_rel32_effect_step 0x1000000e8 7 0xffffff62) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000000e8) (jcc_rel32_effect_exact 0x1000000e8 7 0xffffff62) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 7 then pcAt 0x50 else pcAt 0xee) = _; cases cond s 7 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem atee [DataModel σ] (h : Cursor inputCode origin s 0xee)
    (read : DataReadable s (gpr s 5 + (-0x2c#64)) 4) :
    ∃ t, Cursor inputCode origin t 0xf2 ∧
      gpr t = setReg (gpr s) 15 ((memLoad s.external (gpr s 5 + (-0x2c#64)) 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := exec h 0xf2
    (mov_r32_m32_effect_step_data 0x1000000ee 0x44 (by decide) 7 (.base 5 (.d8 0xd4)) (by decide) (by decide) (by decide))
    (mov_r32_m32_effect_exact_data 0x1000000ee 0x44 (by decide) 7 (.base 5 (.d8 0xd4)) (by decide) (by decide) (by decide))
    ⟨h.rip,read⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 15) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 15,.rip]; simp; exact ne) rfl

private theorem atf2 (h : Cursor inputCode origin s 0xf2) :
    ∃ t, Cursor inputCode origin t 0xf9 ∧
      gpr t = setReg (gpr s) 1 (((gpr s 15 + (-0x10001#64)).setWidth 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := exec h 0xf9
    (lea_r32_rex_effect_step 0x1000000f2 0x41 (by decide) 1 (.base 15 (.d32 0xfffeffff)) (by decide) (by decide) (by decide))
    (lea_r32_rex_effect_exact 0x1000000f2 0x41 (by decide) 1 (.base 15 (.d32 0xfffeffff)) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

private theorem atf9 (h : Cursor inputCode origin s 0xf9) :
    ∃ t, Cursor inputCode origin t 0xfe ∧
      gpr t = setReg (gpr s) 0 (0x1) := by
  obtain ⟨t,go,e⟩ := exec h 0xfe
    (mov_r32_imm32_effect_step 0x1000000f9 0xb8 (by decide) 0x1)
    (mov_r32_imm32_effect_exact 0x1000000f9 0xb8 (by decide) 0x1)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

private theorem atfe (h : Cursor inputCode origin s 0xfe) :
    ∃ t, Cursor inputCode origin t 0x104 ∧
      gpr t = gpr s ∧
      cond t 2 = decide ((dword s 1).toNat < 0xffff0000) := by
  obtain ⟨t,go,e⟩ := exec h 0x104
    (cmp_r32_imm32_effect_step 0x1000000fe 0xf9 0xffff0000 (by decide) (by decide))
    (cmp_r32_imm32_effect_exact 0x1000000fe 0xf9 0xffff0000 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 1) 0xffff0000 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_2,f,Refine.cmpSpec_CF]
    rfl

private theorem at104 [DataModel σ] (h : Cursor inputCode origin s 0x104) :
    ∃ t, Cursor inputCode origin t (if cond s 2 then 0x55 else 0x10a) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := exec h (if cond s 2 then 0x55 else 0x10a)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000104) (jcc_rel32_effect_step 0x100000104 2 0xffffff4b) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000104) (jcc_rel32_effect_exact 0x100000104 2 0xffffff4b) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 2 then pcAt 0x55 else pcAt 0x10a) = _; cases cond s 2 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem at1be [DataModel σ] (h : Cursor outputCode origin s 0x1be)
    (read : DataReadable s 0x10000c018 4) :
    ∃ t, Cursor outputCode origin t 0x1c5 ∧
      gpr t = gpr s ∧
      cond t 4 = (memLoad s.external 0x10000c018 32 == 0x0) := by
  obtain ⟨t,go,e⟩ := exec h 0x1c5
    (cmp_m32_imm8_effect_step_data 0x1000001be (.rip 0xbe53) (by decide) (by decide) (by decide) 0x0)
    (cmp_m32_imm8_effect_exact_data 0x1000001be (.rip 0xbe53) (by decide) (by decide) (by decide) 0x0)
    ⟨h.rip,read⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (memLoad s.external 0x10000c018 32) 0x0 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF]

private theorem at1c5 [DataModel σ] (h : Cursor outputCode origin s 0x1c5) :
    ∃ t, Cursor outputCode origin t (if cond s 4 then 0x2f5 else 0x1cb) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := exec h (if cond s 4 then 0x2f5 else 0x1cb)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000001c5) (jcc_rel32_effect_step 0x1000001c5 4 0x12a) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000001c5) (jcc_rel32_effect_exact 0x1000001c5 4 0x12a) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x2f5 else pcAt 0x1cb) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem at1eb (h : Cursor outputCode origin s 0x1eb) :
    ∃ t, Cursor outputCode origin t 0x1ed ∧
      gpr t = gpr s ∧
      cond t 4 = (dword s 0 == 0) := by
  obtain ⟨t,go,e⟩ := exec h 0x1ed
    (test_r32_r32_effect_step 0x1000001eb 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x1000001eb 0xc0 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have z : (CoreTransfer.status t).ZF = ((dword s 0 &&& dword s 0) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,z,BitVec.and_self]

private theorem at1ed (h : Cursor outputCode origin s 0x1ed) :
    ∃ t, Cursor outputCode origin t 0x1f0 ∧
      gpr t = setReg (gpr s) 0 (mergeGPR 8 (if cond s 4 then 1 else 0) (gpr s 0)) := by
  obtain ⟨t,go,e⟩ := exec h 0x1f0
    (X86Proofs.Lift.StepEffect.atFlags fun c => (setcc_r8_effect_step 0x1000001ed 4 0xc0 (by decide) (by decide) c))
    (X86Proofs.Lift.StepExact.atFlags fun c => (setcc_r8_effect_exact 0x1000001ed 4 0xc0 (by decide) (by decide) c))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

private theorem at1f0 (h : Cursor outputCode origin s 0x1f0) :
    ∃ t, Cursor outputCode origin t 0x1f2 ∧
      gpr t = setReg (gpr s) 0 (mergeGPR 8 (octet s 0 ||| 0x80) (gpr s 0)) := by
  obtain ⟨t,go,e⟩ := exec h 0x1f2
    (or_al_imm8_effect_step 0x1000001f0 0x80)
    (or_al_imm8_effect_exact 0x1000001f0 0x80)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

private theorem at1f5 [DataModel σ] (h : Cursor outputCode origin s 0x1f5)
    (read : DataReadable s 0x10000c008 4) :
    ∃ t, Cursor outputCode origin t 0x1fb ∧
      gpr t = setReg (gpr s) 0 ((memLoad s.external 0x10000c008 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := exec h 0x1fb
    (mov_r32_m32_low_effect_step_data 0x1000001f5 0 (.rip 0xbe0d) (by decide) (by decide) (by decide))
    (mov_r32_m32_low_effect_exact_data 0x1000001f5 0 (.rip 0xbe0d) (by decide) (by decide) (by decide))
    ⟨h.rip,read⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

private theorem at1fb (h : Cursor outputCode origin s 0x1fb) :
    ∃ t, Cursor outputCode origin t 0x1ff ∧
      gpr t = setReg (gpr s) 2 ((gpr s 5 + (-0x2c#64))) := by
  obtain ⟨t,go,e⟩ := exec h 0x1ff
    (lea_r64_effect_step 0x1000001fb 0x48 (by decide) 2 (.base 5 (.d8 0xd4)) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x1000001fb 0x48 (by decide) 2 (.base 5 (.d8 0xd4)) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

private theorem at1ff (h : Cursor outputCode origin s 0x1ff) :
    ∃ t, Cursor outputCode origin t 0x201 ∧
      gpr t = setReg (gpr s) 1 ((dword s 1 ^^^ dword s 1).setWidth 64) := by
  obtain ⟨t,go,e⟩ := exec h 0x201
    (xor_r32_r32_effect_step 0x1000001ff 0xc9 (by decide))
    (xor_r32_r32_effect_exact 0x1000001ff 0xc9 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl

private theorem at201 (h : Cursor outputCode origin s 0x201) :
    ∃ t, Cursor outputCode origin t 0x204 ∧
      gpr t = setReg (gpr s) 9 ((dword s 9 ^^^ dword s 9).setWidth 64) := by
  obtain ⟨t,go,e⟩ := exec h 0x204
    (xor_r32_r32_rex_effect_step 0x100000201 0x45 0xc9 (by decide) (by decide))
    (xor_r32_r32_rex_effect_exact 0x100000201 0x45 0xc9 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 9) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 9,.flags,.rip]; simp; exact ne) rfl

private theorem at210 (h : Cursor outputCode origin s 0x210) :
    ∃ t, Cursor outputCode origin t 0x212 ∧
      gpr t = setReg (gpr s) 6 ((dword s 0).setWidth 64) := by
  obtain ⟨t,go,e⟩ := exec h 0x212
    (mov_r32_r32_effect_step 0x100000210 0xc6 (by decide))
    (mov_r32_r32_effect_exact 0x100000210 0xc6 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

private theorem at212 (h : Cursor outputCode origin s 0x212) :
    ∃ t, Cursor outputCode origin t 0x214 ∧
      gpr t = setReg (gpr s) 6 ((dword s 6 >>> shiftCount 32 (octet s 1)).setWidth 64) := by
  obtain ⟨t,go,e⟩ := exec h 0x214
    (shr_r32_cl_effect_step 0x100000212 0xee (by decide) (by decide))
    (shr_r32_cl_effect_exact 0x100000212 0xee (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.flags,.rip]; simp; exact ne) rfl

private theorem at217 (h : Cursor outputCode origin s 0x217) :
    ∃ t, Cursor outputCode origin t 0x21b ∧
      gpr t = setReg (gpr s) 1 (gpr s 1 + 0x8) := by
  obtain ⟨t,go,e⟩ := exec h 0x21b
    (add_r64_imm8_effect_step 0x100000217 0x48 0xc1 0x8 (by decide) (by decide) (by decide))
    (add_r64_imm8_effect_exact 0x100000217 0x48 0xc1 0x8 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl

private theorem at21b (h : Cursor outputCode origin s 0x21b) :
    ∃ t, Cursor outputCode origin t 0x21e ∧
      gpr t = setReg (gpr s) 2 (gpr s 2 + 1) := by
  obtain ⟨t,go,e⟩ := exec h 0x21e
    (inc_r64_effect_step 0x10000021b 0x48 0xc2 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x10000021b 0x48 0xc2 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.flags,.rip]; simp; exact ne) rfl

private theorem at21e (h : Cursor outputCode origin s 0x21e) :
    ∃ t, Cursor outputCode origin t 0x222 ∧
      gpr t = gpr s ∧
      cond t 5 = !(gpr s 1 == 0x20) := by
  obtain ⟨t,go,e⟩ := exec h 0x222
    (cmp_r64_imm8_effect_step 0x10000021e 0x48 0xf9 0x20 (by decide) (by decide) (by decide))
    (cmp_r64_imm8_effect_exact 0x10000021e 0x48 0xf9 0x20 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (gpr s 1) 0x20 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

private theorem at222 [DataModel σ] (h : Cursor outputCode origin s 0x222) :
    ∃ t, Cursor outputCode origin t (if cond s 5 then 0x210 else 0x224) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := exec h (if cond s 5 then 0x210 else 0x224)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000222) (jcc_rel8_effect_step 0x100000222 5 0xec) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000222) (jcc_rel8_effect_exact 0x100000222 5 0xec) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0x210 else pcAt 0x224) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

omit [Bindings] in
theorem sizeCheck {n : Nat} (fit : n < 2^32) :
    ((word n + (-0x10001#64)).setWidth 32).toNat < 0xffff0000 ↔
      ¬ (0 < n ∧ n ≤ 65536) := by
  rw [BitVec.toNat_setWidth,BitVec.toNat_add,natWord (by omega),
    show (-0x10001#64).toNat = 18446744073709486079 by decide]
  omega

def headerAddr (s : X86.State σ) := gpr s 5 + (-0x2d#64)

def afterHeader (r : ReplyHead) :=
  if r.tag < 7 then if 0 < r.size ∧ r.size ≤ 65536 then 0x10a else 0x55 else 0x50

theorem checkHeader [DataModel σ] (p : Binary.Site inputCode s 0xe4)
    (r : ReplyHead) (src : Resident s.external (headerAddr s) r.bytes)
    (first : DataReadable s (headerAddr s) 1)
    (rest : DataReadable s (bump (headerAddr s) 1) 4) :
    ∃ t, Cursor inputCode s t (afterHeader r) ∧
      (r.tag < 7 → gpr t 15 = word r.size ∧ gpr t 0 = 1) := by
  obtain ⟨tag,len⟩ := r.decode src
  have addr : bump (headerAddr s) 1 = gpr s 5 + (-0x2c#64) := by
    rw [bump,headerAddr,BitVec.add_assoc]; rfl
  rw [addr] at len rest
  obtain ⟨a,pa,ea,flag⟩ := ate4 p.start first
  obtain ⟨b,pb,eb⟩ := ate8 pa
  unfold headerAddr at tag
  rw [flag,tag] at pb
  have cmp : (!(decide (r.tag.toBitVec.toNat ≤ 6))) = true ↔ ¬ r.tag < 7 := by
    change (!decide (r.tag.toNat ≤ 6)) = true ↔ ¬ r.tag.toNat < 7
    simp only [Bool.not_eq_true',decide_eq_false_iff_not]
    omega
  simp only [cmp,ite_not] at pb
  unfold afterHeader
  by_cases valid : r.tag < 7
  · rw [ite_eq_left valid] at pb ⊢
    obtain ⟨c,pc,ec⟩ := atee pb (by rw [eb,ea]; exact rest.of_external_eq pb.mem)
    rw [eb,ea,pb.mem,len,widen32 r.small] at ec
    obtain ⟨d,pd,ed⟩ := atf2 pc
    obtain ⟨e,pe,ee⟩ := atf9 pd
    obtain ⟨f,pf,ef,bound⟩ := atfe pe
    obtain ⟨t,pt,et⟩ := at104 pf
    have low : dword e 1 = (word r.size + (-0x10001#64)).setWidth 32 := by
      rw [dword,ee,ed,ec]
      change (((word r.size + (-0x10001#64)).setWidth 32).setWidth 64).setWidth 32 = _
      simp
    simp only [bound,low,decide_eq_true_eq,sizeCheck r.small,ite_not] at pt
    refine ⟨t,pt,fun _ => ?_⟩
    rw [et,ef,ee,ed,ec]
    exact ⟨rfl,rfl⟩
  · rw [ite_eq_right valid] at pb ⊢
    exact ⟨b,pb,fun v => (valid v).elim⟩

omit [Bindings] in
theorem headerDecision (r : ReplyHead) :
    afterHeader r = 0x10a ↔ Harness.Pipe.command.accepts r.tag r.size = true := by
  simp only [afterHeader,Harness.Pipe.accepts,JobChannel.fits,Harness.argsMax]
  by_cases tag : r.tag < 7
  · rw [ite_eq_left tag]
    split <;> simp_all
  · rw [ite_eq_right tag]
    exact ⟨fun bad => (by decide : (0x50 : Nat) ≠ 0x10a) bad |>.elim,fun h => (tag (of_decide_eq_true h).1).elim⟩

theorem overflow [DataModel σ] (p : Binary.Site outputCode s 0x1be)
    (read : DataReadable s 0x10000c018 4) :
    ∃ t, Cursor outputCode s t
      (if memLoad s.external 0x10000c018 32 = 0 then 0x2f5 else 0x1cb) ∧
      gpr t = gpr s := by
  obtain ⟨a,pa,ea,test⟩ := at1be p.start read
  obtain ⟨t,pt,et⟩ := at1c5 pa
  simp only [test,beq_iff_eq] at pt
  exact ⟨t,pt,et.trans ea⟩

structure Issued (s : X86.State σ) (nr : Word) (buf : Word) (left : Nat) : Prop where
  number : gpr s 0 = nr
  fd : gpr s 7 = nr
  address : gpr s 6 = buf
  length : gpr s 2 = word (min left 4096)
  syscall : CodeIn (codeRange s.RIP [0x0f,0x05]) s

theorem store1f2 [DataModel σ] (h : Binary.Site outputCode s 0x1f2)
    (w : DataWritable s (gpr s 5 + (-0x2d#64)) 1) :
    ∃ t, PutByte s t 0x1f5 (gpr s 5 + (-0x2d#64)) (octet s 0) := by
  refine put h 0x1f5 w (octet s 0)
    (mov_m8_r8_effect_step_data 0x1000001f2 0 (by decide) (.base 5 (.d8 0xd3)) (by decide) (by decide) (by decide))
    (mov_m8_r8_effect_exact_data 0x1000001f2 0 (by decide) (.base 5 (.d8 0xd3)) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM8R8Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM8R8Effect]) rfl)

theorem store214 [DataModel σ] (h : Binary.Site outputCode s 0x214)
    (w : DataWritable s (gpr s 2 + 0x0) 1) :
    ∃ t, PutByte s t 0x217 (gpr s 2 + 0x0) (octet s 6) := by
  refine put h 0x217 w (octet s 6)
    (mov_m8_r8_rex_effect_step_data 0x100000214 0x40 (by decide) 6 (.base 2 .none) (by decide) (by decide) (by decide))
    (mov_m8_r8_rex_effect_exact_data 0x100000214 0x40 (by decide) 6 (.base 2 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM8R8Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM8R8Effect]) rfl)

theorem store1014 [DataModel σ] (h : Binary.Site resetCode s 0x1014)
    (w : DataWritable s (gpr s 7 + 0x8) 8) :
    ∃ t, PutBlock s t 0x101c (gpr s 7 + 0x8) (0#64) := by
  refine putBlock (n := 64) h 0x101c w (0#64)
    (mov_m64_imm32_effect_step_data 0x100001014 0x48 (by decide) (.base 7 (.d8 0x8)) (by decide) (by decide) (by decide) 0x0)
    (mov_m64_imm32_effect_exact_data 0x100001014 0x48 (by decide) (.base 7 (.d8 0x8)) (by decide) (by decide) (by decide) 0x0)
    ⟨h.rip,w⟩ rfl rfl (by rw [movM64Imm32Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM64Imm32Effect]) rfl)

theorem store101c [DataModel σ] (h : Binary.Site resetCode s 0x101c)
    (w : DataWritable s (gpr s 7 + 0x18) 4) :
    ∃ t, PutBlock s t 0x1023 (gpr s 7 + 0x18) (0#32) := by
  refine putBlock (n := 32) h 0x1023 w (0#32)
    (mov_m32_imm32_effect_step_data 0x10000101c (.base 7 (.d8 0x18)) (by decide) (by decide) (by decide) 0x0)
    (mov_m32_imm32_effect_exact_data 0x10000101c (.base 7 (.d8 0x18)) (by decide) (by decide) (by decide) 0x0)
    ⟨h.rip,w⟩ rfl rfl (by rw [movM32Imm32Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM32Imm32Effect]) rfl)

theorem remap [DataModel σ] [Separate σ] {lo hi : Nat} (map : Mapped image s)
    (ch : Binary.Change s t lo hi) (low : endText ≤ lo) (small : lo ≤ 2^64) : Mapped image t := by
  apply ch.mapped map _ small
  have base : Startup.base image = entry.toNat := startup.2.2.2.2.1
  rw [base,width]
  exact Nat.le_trans (by decide : entry.toNat + 0x2324 ≤ endText) low

theorem resetFields [DataModel σ] [Separate σ] (p : Binary.Site resetCode s 0x1014)
    (map : Mapped image s) (rp : gpr s 7 = 0x10000c000)
    (len : DataWritable s 0x10000c008 8) (flag : DataWritable s 0x10000c018 4) :
    ∃ t, Steps s t 2 ∧ t.RIP = pcAt 0x1023 ∧ gpr t = gpr s ∧
      t.external = memStore (memStore s.external 0x10000c008 (0#64)) 0x10000c018 (0#32) := by
  obtain ⟨a,wa⟩ := store1014 p (by rw [rp]; exact len)
  rw [rp] at wa
  have next := remap map wa.change (by decide) (by decide)
  obtain ⟨t,wt⟩ := store101c (site resetFound next wa.ready wa.rip p.wide)
    (by rw [wa.regs,rp]; exact wa.change.write flag)
  rw [wa.regs,rp] at wt
  refine ⟨t,.cons wa.next (.cons wt.next (.nil _)),wt.rip,wt.regs.trans wa.regs,?_⟩
  rw [wt.mem,wa.mem]
  rfl

def resultTag (ok : Bool) : UInt8 := if ok then 0x80 else 0x81

theorem storeTag [DataModel σ] [Separate σ] (p : Binary.Site outputCode s 0x1eb)
    (space : DataWritable s (headerAddr s) 1) :
    ∃ t, LocalPath outputCode s t ∧ t.RIP = pcAt 0x1f5 ∧ ReadyToStep t ∧
      gpr t 5 = gpr s 5 ∧ Binary.Change s t (headerAddr s).toNat ((headerAddr s).toNat + 1) ∧
      Resident t.external (headerAddr s) [resultTag (dword s 0 != 0)] := by
  obtain ⟨a,pa,ea,test⟩ := at1eb p.start
  obtain ⟨b,pb,eb⟩ := at1ed pa
  obtain ⟨c,pc,ec⟩ := at1f0 pb
  have addr : gpr c 5 = gpr s 5 := by rw [ec,eb,ea]; rfl
  have mid : octet b 0 = if dword s 0 == 0 then 1 else 0 := by
    rw [octet,eb,test]
    exact narrow _ _
  have out : UInt8.ofBitVec (octet c 0) = resultTag (dword s 0 != 0) := by
    have x : octet c 0 = octet b 0 ||| 0x80 := by rw [octet,ec]; exact narrow _ _
    rw [x,mid,resultTag,bne]
    cases (dword s 0 == 0) <;> rfl
  obtain ⟨t,w⟩ := store1f2 pc.toSite (by rw [addr]; exact space.of_external_eq pc.mem)
  rw [addr] at w
  refine ⟨t,w.path pc,w.rip,w.ready,by rw [w.regs,addr],(Binary.Change.still pc.mem).then w.change,?_⟩
  rw [← out]
  exact one_byte w.read

def sizePC (i : Nat) := if i < 4 then 0x210 else 0x224

structure SizeState (x : Word) (v : BitVec 32) (i : Nat) (s : X86.State σ) : Prop where
  pos : Binary.Site outputCode s (sizePC i)
  mapped : Mapped image s
  ptr : gpr s 2 = bump x i
  shift : gpr s 1 = shiftWord i
  size : dword s 0 = v

theorem sizeDigit [DataModel σ] [Separate σ] {x : Word} {v : BitVec 32} {i : Nat}
    (st : SizeState x v i s) (space : WritableRange s x 4) (lt : i < 4) :
    ∃ t, ByteStep outputCode s t (bump x i) (ofLength v i) ∧ SizeState x v (i+1) t := by
  have p := st.pos
  rw [sizePC,ite_eq_left lt] at p
  obtain ⟨a,pa,ea⟩ := at210 p.start
  obtain ⟨b,pb,eb⟩ := at212 pa
  have dst : gpr b 2 + 0 = bump x i := by
    rw [eb,ea]; exact (Controller.plus_zero _).trans st.ptr
  have count' : shiftCount 32 (octet a 1) = i*8 := by
    have old : gpr a 1 = shiftWord i := by rw [ea]; exact st.shift
    rw [octet,old,shift_count lt]
  have val : dword a 6 = v := by rw [dword,ea]; exact (low32 _).trans st.size
  have digit : UInt8.ofBitVec (octet b 6) = ofLength v i := by
    rw [octet,eb,count',val]; exact length_byte _ _
  obtain ⟨c,w⟩ := store214 pb.toSite (by rw [dst]; exact (space.bytes i lt).of_external_eq pb.mem)
  rw [dst] at w
  have map := remap st.mapped ((Binary.Change.still pb.mem).then w.change)
    (by rw [space.address lt]; exact Nat.le_trans space.start (Nat.le_add_right ..))
    (Nat.le_of_lt (bump x i).isLt)
  obtain ⟨d,pd,ed⟩ := at217 (site outputFound map w.ready w.rip p.wide).start
  obtain ⟨e,pe,ee⟩ := at21b pd
  obtain ⟨f,pf,ef,test⟩ := at21e pe
  obtain ⟨t,pt,et⟩ := at222 pf
  have shift : gpr e 1 = shiftWord (i+1) := by
    have prev : gpr c 1 = shiftWord i := by rw [w.regs,eb,ea]; exact st.shift
    rw [ee,ed,prev]; exact next_shift _
  simp only [test,shift,back_edge lt,decide_eq_true_eq] at pt
  refine ⟨t,w.between pb pt digit,pt.toSite,?_,?_,?_,?_⟩
  · exact remap map (Binary.Change.still (lo := endText) (hi := endText) pt.mem) (Nat.le_refl _) (by decide)
  · have ptr : gpr d 2 = bump x i := by rw [ed,w.regs,eb,ea]; exact st.ptr
    rw [et,ef,ee,ptr,bump_add]; rfl
  · rw [et,ef,shift]
  · rw [dword,et,ef,ee,ed,w.regs,eb,ea]; exact st.size

theorem encodeSize [DataModel σ] [Separate σ] {x : Word} {v : BitVec 32}
    (st : SizeState x v 0 s) (space : WritableRange s x 4) :
    ∃ t, LocalPath outputCode s t ∧ t.RIP = pcAt 0x224 ∧
      Binary.Change s t x.toNat (x.toNat+4) ∧ Resident t.external x (le32 v.toNat) := by
  obtain ⟨t,path,last,ch,mem⟩ := fillAt outputCode (le32 v.toNat)
    (SizeState x v) space.bound st (by
      intro i lt b state delta
      rw [← digitValue _ lt]
      exact sizeDigit state (space.move delta) lt)
  exact ⟨t,path,last.pos.rip,ch,mem⟩

structure HeaderSpace [DataModel σ] (s : X86.State σ) (n : Nat) : Prop where
  pc : Binary.Site outputCode s 0x1eb
  mapped : Mapped image s
  space : WritableRange s (headerAddr s) 5
  above : 0x10000c010 ≤ (headerAddr s).toNat
  readable : DataReadable s 0x10000c008 4
  bytes : Resident s.external 0x10000c008 (le32 n)
  fits : n < 2^32

theorem buildHeader [DataModel σ] [Separate σ] {n : Nat} (h : HeaderSpace s n) :
    ∃ t, LocalPath outputCode s t ∧ t.RIP = pcAt 0x224 ∧
      Resident t.external (headerAddr s) (resultTag (dword s 0 != 0) :: le32 n) := by
  have bound := h.space.bound
  obtain ⟨a,path,ip,ready,bp,ch,tag⟩ := storeTag h.pc
    (by simpa only [bump_zero] using h.space.bytes 0 (by decide))
  have map := remap h.mapped ch h.space.start (by omega)
  have data := ch.resident h.bytes
    (by rw [show (le32 n).length = 4 by rfl]; exact Nat.le_trans (by decide) h.above) (by omega)
  have len := resident32 (x := n.toUInt8) (y := (n/256).toUInt8)
    (z := (n/65536).toUInt8) (w := (n/16777216).toUInt8) (xs := []) data
  rw [le32_exact h.fits] at len
  obtain ⟨b,pb,eb⟩ := at1f5 (site outputFound map ready ip h.pc.wide).start (ch.read h.readable)
  obtain ⟨c,pc,ec⟩ := at1fb pb
  obtain ⟨d,pd,ed⟩ := at1ff pc
  obtain ⟨e,pe,ee⟩ := at201 pd
  obtain ⟨f,pf,ef⟩ := exec pe 0x210
    (nop_m_effect_step 0x100000204 [0x66,0x66,0x66,0x2e] (by decide) (by decide)
      (.sib 0 (some 0) 0 (.d32 0)) (by decide) (by decide) (by decide))
    (nop_m_effect_exact 0x100000204 [0x66,0x66,0x66,0x2e] (by decide) (by decide)
      (.sib 0 (some 0) 0 (.d32 0)) (by decide) (by decide) (by decide))
    pe.rip rfl rfl rfl rfl
  have regs : gpr f = gpr e :=
    funext fun j => ef.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl
  have same := Binary.Change.still (lo := endText) (hi := endText) pf.mem
  have st : SizeState (bump (headerAddr s) 1) (memLoad a.external 0x10000c008 32) 0 f := by
    refine ⟨pf.toSite,remap map same (Nat.le_refl _) (by decide),?_,?_,?_⟩
    · have fp : gpr b 5 = gpr s 5 := by rw [eb]; exact bp
      rw [regs,ee,ed,ec,fp,bump_zero,bump,headerAddr,BitVec.add_assoc]
      rfl
    · rw [regs,ee,ed,BitVec.xor_self]; rfl
    · rw [dword,regs,ee,ed,ec,eb]; exact low32 _
  have space : WritableRange f (bump (headerAddr s) 1) 4 :=
    ((h.space.slice (by decide) (by omega)).move ch).move same
  obtain ⟨t,tail,pc',delta,body⟩ := encodeSize st space
  rw [len] at body
  have next : (bump (headerAddr s) 1).toNat = (headerAddr s).toNat + 1 :=
    h.space.address (by decide)
  have old := delta.resident (show Resident f.external _ _ from by rw [pf.mem]; exact tag)
    (by rw [next]; exact Nat.le_refl _) (by omega)
  exact ⟨t,(path.join pf.route).join tail,pc',old.append body⟩

inductive Move where
  | eof
  | failed
  | advance (n : Nat)
  deriving DecidableEq

def sanitize (ok overflowed : Bool) (body : Bytes) : Harness.Frame :=
  if overflowed || !Harness.text body then
    ⟨0x81,Harness.literal "tools: non-text or oversized output"⟩
  else ⟨resultTag ok,body⟩

end JobChannel.HTTPS.Agent.ToolsElf
