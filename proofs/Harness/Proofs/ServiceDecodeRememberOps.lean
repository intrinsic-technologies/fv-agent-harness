import Harness.Proofs.ServiceDecodeHistoryOps

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

namespace JobChannel.HTTPS.Agent.ServiceElf.Decode
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open _root_.JobChannel.Harness

def rememberCode : Region := ⟨0x45e6, [
    0x55,0x48,0x89,0xe5,0x41,0x57,0x41,0x56,0x41,0x55,0x41,0x54,0x53,0x50,0x41,0xbe,
    0x01,0x00,0x00,0x00,0x85,0xff,0x0f,0x84,0xca,0x00,0x00,0x00,0x89,0xfb,0x89,0xf8,
    0x4c,0x8d,0x3c,0x80,0x4c,0x8d,0x25,0x3f,0x31,0x8a,0x00,0x45,0x31,0xf6,0x43,0x83,
    0x3c,0xbc,0x03,0x0f,0x85,0xad,0x00,0x00,0x00,0x43,0x8b,0x7c,0xbc,0x0c,0x48,0x8d,
    0x05,0x45,0x31,0x9e,0x00,0x80,0x3c,0x07,0x00,0x0f,0x84,0x97,0x00,0x00,0x00,0x48,
    0x01,0xc7,0xe8,0x8b,0xba,0xff,0xff,0x48,0x3d,0x00,0x00,0x10,0x00,0x0f,0x87,0x83,
    0x00,0x00,0x00,0x8b,0x05,0xf5,0x30,0x8a,0x00,0x3d,0x89,0x00,0x00,0x00,0x74,0x76,
    0x85,0xc0,0x74,0x55,0x4f,0x8d,0x2c,0xbc,0x49,0x83,0xc5,0x0c,0x4c,0x8d,0x3d,0x17,
    0x31,0xde,0x00,0x45,0x31,0xf6,0x45,0x31,0xe4,0x41,0x8b,0x7d,0x00,0x48,0x8d,0x15,
    0xf6,0x30,0x9e,0x00,0x48,0x01,0xd7,0x41,0x8b,0x07,0x48,0x8d,0x04,0x80,0x48,0x8d,
    0x0d,0xc5,0x30,0x8a,0x00,0x8b,0x74,0x81,0x0c,0x48,0x01,0xd6,0xe8,0x49,0xba,0xff,
    0xff,0x85,0xc0,0x74,0x31,0x49,0xff,0xc4,0x8b,0x05,0xa0,0x30,0x8a,0x00,0x49,0x83,
    0xc7,0x04,0x49,0x39,0xc4,0x72,0xc2,0xeb,0x02,0x31,0xc0,0x8d,0x48,0x01,0x89,0x0d,
    0x8a,0x30,0x8a,0x00,0x89,0xc0,0x48,0x8d,0x0d,0xbd,0x30,0xde,0x00,0x89,0x1c,0x81,
    0x41,0xbe,0x01,0x00,0x00,0x00,0x44,0x89,0xf0,0x48,0x83,0xc4,0x08,0x5b,0x41,0x5c,
    0x41,0x5d,0x41,0x5e,0x41,0x5f,0x5d,0xc3]⟩

theorem rememberFound : rememberCode.found image := sectionAt (by decide +kernel)

variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u origin : X86.State σ}

theorem x45e7 (h : Cursor rememberCode origin s 0x45e7) :
    ∃ t, Cursor rememberCode origin t 0x45ea ∧
      gpr t = setReg (gpr s) 5 (gpr s 4) := by
  obtain ⟨t,go,e⟩ := exec h 0x45ea
    (mov_r64_r64_effect_step 0x1000045e7 0x48 0xe5 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x1000045e7 0x48 0xe5 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 5) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 5,.rip]; simp; exact ne) rfl

theorem x45f3 [DataModel σ] [StackModel σ] (h : Binary.Site rememberCode s 0x45f3)
    (w : DataWritable s (pushAddr s) 8) : ∃ t, Pushed s t 0x45f4 (gpr s 0) :=
  h.pushReg w 0x45f4 0 1
    (push_r64_effect_step_data 0x1000045f3 0x50 (by decide))
    (push_r64_effect_exact_data 0x1000045f3 0x50 (by decide)) rfl rfl rfl

theorem x45f4 (h : Cursor rememberCode origin s 0x45f4) :
    ∃ t, Cursor rememberCode origin t 0x45fa ∧
      gpr t = setReg (gpr s) 14 (((0x1 : BitVec 32)).setWidth 64) := by
  obtain ⟨t,go,e⟩ := exec h 0x45fa
    (mov_r32_imm32_rex_effect_step 0x1000045f4 0x41 0xbe (by decide) (by decide) 0x1)
    (mov_r32_imm32_rex_effect_exact 0x1000045f4 0x41 0xbe (by decide) (by decide) 0x1)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 14) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 14,.rip]; simp; exact ne) rfl

theorem x45fa (h : Cursor rememberCode origin s 0x45fa) :
    ∃ t, Cursor rememberCode origin t 0x45fc ∧
      gpr t = gpr s ∧
      cond t 4 = (dword s 7 == 0) := by
  obtain ⟨t,go,e⟩ := exec h 0x45fc
    (test_r32_r32_effect_step 0x1000045fa 0xff (by decide))
    (test_r32_r32_effect_exact 0x1000045fa 0xff (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((dword s 7 &&& dword s 7) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,f,BitVec.and_self]

theorem x45fc [DataModel σ] (h : Cursor rememberCode origin s 0x45fc) :
    ∃ t, Cursor rememberCode origin t (if cond s 4 then 0x46cc else 0x4602) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := exec h (if cond s 4 then 0x46cc else 0x4602)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000045fc)
      (jcc_rel32_effect_step 0x1000045fc 4 0xca) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000045fc)
      (jcc_rel32_effect_exact 0x1000045fc 4 0xca) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x46cc else pcAt 0x4602) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x4602 (h : Cursor rememberCode origin s 0x4602) :
    ∃ t, Cursor rememberCode origin t 0x4604 ∧
      gpr t = setReg (gpr s) 3 ((dword s 7).setWidth 64) := by
  obtain ⟨t,go,e⟩ := exec h 0x4604
    (mov_r32_r32_effect_step 0x100004602 0xfb (by decide))
    (mov_r32_r32_effect_exact 0x100004602 0xfb (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 3) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 3,.rip]; simp; exact ne) rfl

theorem x4604 (h : Cursor rememberCode origin s 0x4604) :
    ∃ t, Cursor rememberCode origin t 0x4606 ∧
      gpr t = setReg (gpr s) 0 ((dword s 7).setWidth 64) := by
  obtain ⟨t,go,e⟩ := exec h 0x4606
    (mov_r32_r32_effect_step 0x100004604 0xf8 (by decide))
    (mov_r32_r32_effect_exact 0x100004604 0xf8 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem x4606 (h : Cursor rememberCode origin s 0x4606) :
    ∃ t, Cursor rememberCode origin t 0x460a ∧
      gpr t = setReg (gpr s) 15 ((gpr s 0 + (gpr s 0 <<< (2 : Nat)) + 0)) := by
  obtain ⟨t,go,e⟩ := exec h 0x460a
    (lea_r64_effect_step 0x100004606 0x4c (by decide) 7 (.sib 0 (some 0) 2 .none) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100004606 0x4c (by decide) 7 (.sib 0 (some 0) 2 .none) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 15) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 15,.rip]; simp; exact ne) rfl

theorem x460a (h : Cursor rememberCode origin s 0x460a) :
    ∃ t, Cursor rememberCode origin t 0x4611 ∧
      gpr t = setReg (gpr s) 12 (0x1008a7750) := by
  obtain ⟨t,go,e⟩ := exec h 0x4611
    (lea_r64_effect_step 0x10000460a 0x4c (by decide) 4 (.rip 0x8a313f) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x10000460a 0x4c (by decide) 4 (.rip 0x8a313f) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 12) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 12,.rip]; simp; exact ne) rfl

theorem x4611 (h : Cursor rememberCode origin s 0x4611) :
    ∃ t, Cursor rememberCode origin t 0x4614 ∧
      gpr t = setReg (gpr s) 14 ((dword s 14 ^^^ dword s 14).setWidth 64) := by
  obtain ⟨t,go,e⟩ := exec h 0x4614
    (xor_r32_r32_rex_effect_step 0x100004611 0x45 0xf6 (by decide) (by decide))
    (xor_r32_r32_rex_effect_exact 0x100004611 0x45 0xf6 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 14) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 14,.flags,.rip]; simp; exact ne) rfl

theorem x4614 [DataModel σ] (h : Cursor rememberCode origin s 0x4614) (rd : DataReadable s (gpr s 12 + (gpr s 15 <<< (2 : Nat)) + 0) 4) :
    ∃ t, Cursor rememberCode origin t 0x4619 ∧
      gpr t = gpr s ∧
      cond t 5 = !(memLoad s.external (gpr s 12 + (gpr s 15 <<< (2 : Nat)) + 0) 32 == (0x3 : BitVec 32)) := by
  obtain ⟨t,go,e⟩ := exec h 0x4619
    (cmp_m32_imm8_rex_effect_step_data 0x100004614 0x43 (by decide) (.sib 12 (some 15) 2 .none) (by decide) (by decide) (by decide) 0x3)
    (cmp_m32_imm8_rex_effect_exact_data 0x100004614 0x43 (by decide) (.sib 12 (some 15) 2 .none) (by decide) (by decide) (by decide) 0x3)
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (memLoad s.external (gpr s 12 + (gpr s 15 <<< (2 : Nat)) + 0) 32) ((0x3 : BitVec 32)) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

theorem x4619 [DataModel σ] (h : Cursor rememberCode origin s 0x4619) :
    ∃ t, Cursor rememberCode origin t (if cond s 5 then 0x46cc else 0x461f) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := exec h (if cond s 5 then 0x46cc else 0x461f)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100004619)
      (jcc_rel32_effect_step 0x100004619 5 0xad) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100004619)
      (jcc_rel32_effect_exact 0x100004619 5 0xad) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0x46cc else pcAt 0x461f) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x461f [DataModel σ] (h : Cursor rememberCode origin s 0x461f) (rd : DataReadable s (gpr s 12 + (gpr s 15 <<< (2 : Nat)) + 0xc) 4) :
    ∃ t, Cursor rememberCode origin t 0x4624 ∧
      gpr t = setReg (gpr s) 7 ((memLoad s.external (gpr s 12 + (gpr s 15 <<< (2 : Nat)) + 0xc) 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := exec h 0x4624
    (mov_r32_m32_effect_step_data 0x10000461f 0x43 (by decide) 7 (.sib 12 (some 15) 2 (.d8 0xc)) (by decide) (by decide) (by decide))
    (mov_r32_m32_effect_exact_data 0x10000461f 0x43 (by decide) 7 (.sib 12 (some 15) 2 (.d8 0xc)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem x4624 (h : Cursor rememberCode origin s 0x4624) :
    ∃ t, Cursor rememberCode origin t 0x462b ∧
      gpr t = setReg (gpr s) 0 (0x1009e7770) := by
  obtain ⟨t,go,e⟩ := exec h 0x462b
    (lea_r64_effect_step 0x100004624 0x48 (by decide) 0 (.rip 0x9e3145) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100004624 0x48 (by decide) 0 (.rip 0x9e3145) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem x462b [DataModel σ] (h : Cursor rememberCode origin s 0x462b) (rd : DataReadable s (gpr s 7 + (gpr s 0 <<< (0 : Nat)) + 0) 1) :
    ∃ t, Cursor rememberCode origin t 0x462f ∧
      gpr t = gpr s ∧
      cond t 4 = (memLoad s.external (gpr s 7 + (gpr s 0 <<< (0 : Nat)) + 0) 8 == (0x0 : BitVec 8)) := by
  obtain ⟨t,go,e⟩ := exec h 0x462f
    (cmp_m8_imm8_effect_step_data 0x10000462b (.sib 7 (some 0) 0 .none) (by decide) (by decide) (by decide) 0x0)
    (cmp_m8_imm8_effect_exact_data 0x10000462b (.sib 7 (some 0) 0 .none) (by decide) (by decide) (by decide) 0x0)
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (memLoad s.external (gpr s 7 + (gpr s 0 <<< (0 : Nat)) + 0) 8) ((0x0 : BitVec 8)) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF]

theorem x462f [DataModel σ] (h : Cursor rememberCode origin s 0x462f) :
    ∃ t, Cursor rememberCode origin t (if cond s 4 then 0x46cc else 0x4635) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := exec h (if cond s 4 then 0x46cc else 0x4635)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000462f)
      (jcc_rel32_effect_step 0x10000462f 4 0x97) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000462f)
      (jcc_rel32_effect_exact 0x10000462f 4 0x97) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x46cc else pcAt 0x4635) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x4635 (h : Cursor rememberCode origin s 0x4635) :
    ∃ t, Cursor rememberCode origin t 0x4638 ∧
      gpr t = setReg (gpr s) 7 (gpr s 7 + gpr s 0) := by
  obtain ⟨t,go,e⟩ := exec h 0x4638
    (add_r64_r64_effect_step 0x100004635 0x48 0xc7 (by decide) (by decide))
    (add_r64_r64_effect_exact 0x100004635 0x48 0xc7 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.flags,.rip]; simp; exact ne) rfl

theorem x4638 [DataModel σ] [StackModel σ] (h : Binary.Site rememberCode s 0x4638)
    (w : DataWritable s (pushAddr s) 8) : ∃ t, Pushed s t 0xc8 (pcAt 0x463d) :=
  h.direct w 0xc8 0x463d 0xffffba8b rfl rfl rfl rfl (by decide)

theorem x463d (h : Cursor rememberCode origin s 0x463d) :
    ∃ t, Cursor rememberCode origin t 0x4643 ∧
      gpr t = gpr s ∧
      cond t 7 = !decide ((gpr s 0).toNat ≤ ((0x100000 : BitVec 64)).toNat) := by
  obtain ⟨t,go,e⟩ := exec h 0x4643
    (cmp_rax_imm32_effect_step 0x10000463d 0x48 0x100000 (by decide))
    (cmp_rax_imm32_effect_exact 0x10000463d 0x48 0x100000 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (gpr s 0) ((0x100000 : BitVec 64)) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_7,f,Refine.cmpSpec_CF,cmpSpec_ZF,Refine.toNat_lt_or_beq]

theorem x4643 [DataModel σ] (h : Cursor rememberCode origin s 0x4643) :
    ∃ t, Cursor rememberCode origin t (if cond s 7 then 0x46cc else 0x4649) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := exec h (if cond s 7 then 0x46cc else 0x4649)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100004643)
      (jcc_rel32_effect_step 0x100004643 7 0x83) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100004643)
      (jcc_rel32_effect_exact 0x100004643 7 0x83) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 7 then pcAt 0x46cc else pcAt 0x4649) = _; cases cond s 7 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x4649 [DataModel σ] (h : Cursor rememberCode origin s 0x4649) (rd : DataReadable s 0x1008a7744 4) :
    ∃ t, Cursor rememberCode origin t 0x464f ∧
      gpr t = setReg (gpr s) 0 ((memLoad s.external 0x1008a7744 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := exec h 0x464f
    (mov_r32_m32_low_effect_step_data 0x100004649 0 (.rip 0x8a30f5) (by decide) (by decide) (by decide))
    (mov_r32_m32_low_effect_exact_data 0x100004649 0 (.rip 0x8a30f5) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem x464f (h : Cursor rememberCode origin s 0x464f) :
    ∃ t, Cursor rememberCode origin t 0x4654 ∧
      gpr t = gpr s ∧
      cond t 4 = (dword s 0 == (0x89 : BitVec 32)) := by
  obtain ⟨t,go,e⟩ := exec h 0x4654
    (cmp_eax_imm32_effect_step 0x10000464f 0x89)
    (cmp_eax_imm32_effect_exact 0x10000464f 0x89)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 0) ((0x89 : BitVec 32)) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF]

theorem x4654 [DataModel σ] (h : Cursor rememberCode origin s 0x4654) :
    ∃ t, Cursor rememberCode origin t (if cond s 4 then 0x46cc else 0x4656) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := exec h (if cond s 4 then 0x46cc else 0x4656)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100004654)
      (jcc_rel8_effect_step 0x100004654 4 0x76) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100004654)
      (jcc_rel8_effect_exact 0x100004654 4 0x76) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x46cc else pcAt 0x4656) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x4656 (h : Cursor rememberCode origin s 0x4656) :
    ∃ t, Cursor rememberCode origin t 0x4658 ∧
      gpr t = gpr s ∧
      cond t 4 = (dword s 0 == 0) := by
  obtain ⟨t,go,e⟩ := exec h 0x4658
    (test_r32_r32_effect_step 0x100004656 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x100004656 0xc0 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((dword s 0 &&& dword s 0) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,f,BitVec.and_self]

theorem x4658 [DataModel σ] (h : Cursor rememberCode origin s 0x4658) :
    ∃ t, Cursor rememberCode origin t (if cond s 4 then 0x46af else 0x465a) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := exec h (if cond s 4 then 0x46af else 0x465a)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100004658)
      (jcc_rel8_effect_step 0x100004658 4 0x55) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100004658)
      (jcc_rel8_effect_exact 0x100004658 4 0x55) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x46af else pcAt 0x465a) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x465a (h : Cursor rememberCode origin s 0x465a) :
    ∃ t, Cursor rememberCode origin t 0x465e ∧
      gpr t = setReg (gpr s) 13 ((gpr s 12 + (gpr s 15 <<< (2 : Nat)) + 0)) := by
  obtain ⟨t,go,e⟩ := exec h 0x465e
    (lea_r64_effect_step 0x10000465a 0x4f (by decide) 5 (.sib 12 (some 15) 2 .none) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x10000465a 0x4f (by decide) 5 (.sib 12 (some 15) 2 .none) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 13) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 13,.rip]; simp; exact ne) rfl

theorem x465e (h : Cursor rememberCode origin s 0x465e) :
    ∃ t, Cursor rememberCode origin t 0x4662 ∧
      gpr t = setReg (gpr s) 13 (gpr s 13 + 0xc) := by
  obtain ⟨t,go,e⟩ := exec h 0x4662
    (add_r64_imm8_effect_step 0x10000465e 0x49 0xc5 0xc (by decide) (by decide) (by decide))
    (add_r64_imm8_effect_exact 0x10000465e 0x49 0xc5 0xc (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 13) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 13,.flags,.rip]; simp; exact ne) rfl

theorem x4662 (h : Cursor rememberCode origin s 0x4662) :
    ∃ t, Cursor rememberCode origin t 0x4669 ∧
      gpr t = setReg (gpr s) 15 (0x100de7780) := by
  obtain ⟨t,go,e⟩ := exec h 0x4669
    (lea_r64_effect_step 0x100004662 0x4c (by decide) 7 (.rip 0xde3117) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100004662 0x4c (by decide) 7 (.rip 0xde3117) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 15) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 15,.rip]; simp; exact ne) rfl

theorem x4669 (h : Cursor rememberCode origin s 0x4669) :
    ∃ t, Cursor rememberCode origin t 0x466c ∧
      gpr t = setReg (gpr s) 14 ((dword s 14 ^^^ dword s 14).setWidth 64) := by
  obtain ⟨t,go,e⟩ := exec h 0x466c
    (xor_r32_r32_rex_effect_step 0x100004669 0x45 0xf6 (by decide) (by decide))
    (xor_r32_r32_rex_effect_exact 0x100004669 0x45 0xf6 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 14) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 14,.flags,.rip]; simp; exact ne) rfl

theorem x466c (h : Cursor rememberCode origin s 0x466c) :
    ∃ t, Cursor rememberCode origin t 0x466f ∧
      gpr t = setReg (gpr s) 12 ((dword s 12 ^^^ dword s 12).setWidth 64) := by
  obtain ⟨t,go,e⟩ := exec h 0x466f
    (xor_r32_r32_rex_effect_step 0x10000466c 0x45 0xe4 (by decide) (by decide))
    (xor_r32_r32_rex_effect_exact 0x10000466c 0x45 0xe4 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 12) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 12,.flags,.rip]; simp; exact ne) rfl

theorem x466f [DataModel σ] (h : Cursor rememberCode origin s 0x466f) (rd : DataReadable s (gpr s 13 + 0x0) 4) :
    ∃ t, Cursor rememberCode origin t 0x4673 ∧
      gpr t = setReg (gpr s) 7 ((memLoad s.external (gpr s 13 + 0x0) 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := exec h 0x4673
    (mov_r32_m32_effect_step_data 0x10000466f 0x41 (by decide) 7 (.base 13 (.d8 0x0)) (by decide) (by decide) (by decide))
    (mov_r32_m32_effect_exact_data 0x10000466f 0x41 (by decide) 7 (.base 13 (.d8 0x0)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem x4673 (h : Cursor rememberCode origin s 0x4673) :
    ∃ t, Cursor rememberCode origin t 0x467a ∧
      gpr t = setReg (gpr s) 2 (0x1009e7770) := by
  obtain ⟨t,go,e⟩ := exec h 0x467a
    (lea_r64_effect_step 0x100004673 0x48 (by decide) 2 (.rip 0x9e30f6) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100004673 0x48 (by decide) 2 (.rip 0x9e30f6) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem x467a (h : Cursor rememberCode origin s 0x467a) :
    ∃ t, Cursor rememberCode origin t 0x467d ∧
      gpr t = setReg (gpr s) 7 (gpr s 7 + gpr s 2) := by
  obtain ⟨t,go,e⟩ := exec h 0x467d
    (add_r64_r64_effect_step 0x10000467a 0x48 0xd7 (by decide) (by decide))
    (add_r64_r64_effect_exact 0x10000467a 0x48 0xd7 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.flags,.rip]; simp; exact ne) rfl

theorem x467d [DataModel σ] (h : Cursor rememberCode origin s 0x467d) (rd : DataReadable s (gpr s 15 + 0) 4) :
    ∃ t, Cursor rememberCode origin t 0x4680 ∧
      gpr t = setReg (gpr s) 0 ((memLoad s.external (gpr s 15 + 0) 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := exec h 0x4680
    (mov_r32_m32_effect_step_data 0x10000467d 0x41 (by decide) 0 (.base 15 .none) (by decide) (by decide) (by decide))
    (mov_r32_m32_effect_exact_data 0x10000467d 0x41 (by decide) 0 (.base 15 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem x4680 (h : Cursor rememberCode origin s 0x4680) :
    ∃ t, Cursor rememberCode origin t 0x4684 ∧
      gpr t = setReg (gpr s) 0 ((gpr s 0 + (gpr s 0 <<< (2 : Nat)) + 0)) := by
  obtain ⟨t,go,e⟩ := exec h 0x4684
    (lea_r64_effect_step 0x100004680 0x48 (by decide) 0 (.sib 0 (some 0) 2 .none) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100004680 0x48 (by decide) 0 (.sib 0 (some 0) 2 .none) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem x4684 (h : Cursor rememberCode origin s 0x4684) :
    ∃ t, Cursor rememberCode origin t 0x468b ∧
      gpr t = setReg (gpr s) 1 (0x1008a7750) := by
  obtain ⟨t,go,e⟩ := exec h 0x468b
    (lea_r64_effect_step 0x100004684 0x48 (by decide) 1 (.rip 0x8a30c5) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100004684 0x48 (by decide) 1 (.rip 0x8a30c5) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem x468b [DataModel σ] (h : Cursor rememberCode origin s 0x468b) (rd : DataReadable s (gpr s 1 + (gpr s 0 <<< (2 : Nat)) + 0xc) 4) :
    ∃ t, Cursor rememberCode origin t 0x468f ∧
      gpr t = setReg (gpr s) 6 ((memLoad s.external (gpr s 1 + (gpr s 0 <<< (2 : Nat)) + 0xc) 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := exec h 0x468f
    (mov_r32_m32_low_effect_step_data 0x10000468b 6 (.sib 1 (some 0) 2 (.d8 0xc)) (by decide) (by decide) (by decide))
    (mov_r32_m32_low_effect_exact_data 0x10000468b 6 (.sib 1 (some 0) 2 (.d8 0xc)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem x468f (h : Cursor rememberCode origin s 0x468f) :
    ∃ t, Cursor rememberCode origin t 0x4692 ∧
      gpr t = setReg (gpr s) 6 (gpr s 6 + gpr s 2) := by
  obtain ⟨t,go,e⟩ := exec h 0x4692
    (add_r64_r64_effect_step 0x10000468f 0x48 0xd6 (by decide) (by decide))
    (add_r64_r64_effect_exact 0x10000468f 0x48 0xd6 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.flags,.rip]; simp; exact ne) rfl

theorem x4692 [DataModel σ] [StackModel σ] (h : Binary.Site rememberCode s 0x4692)
    (w : DataWritable s (pushAddr s) 8) : ∃ t, Pushed s t 0xe0 (pcAt 0x4697) :=
  h.direct w 0xe0 0x4697 0xffffba49 rfl rfl rfl rfl (by decide)

theorem x4697 (h : Cursor rememberCode origin s 0x4697) :
    ∃ t, Cursor rememberCode origin t 0x4699 ∧
      gpr t = gpr s ∧
      cond t 4 = (dword s 0 == 0) := by
  obtain ⟨t,go,e⟩ := exec h 0x4699
    (test_r32_r32_effect_step 0x100004697 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x100004697 0xc0 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((dword s 0 &&& dword s 0) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,f,BitVec.and_self]

theorem x4699 [DataModel σ] (h : Cursor rememberCode origin s 0x4699) :
    ∃ t, Cursor rememberCode origin t (if cond s 4 then 0x46cc else 0x469b) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := exec h (if cond s 4 then 0x46cc else 0x469b)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100004699)
      (jcc_rel8_effect_step 0x100004699 4 0x31) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100004699)
      (jcc_rel8_effect_exact 0x100004699 4 0x31) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x46cc else pcAt 0x469b) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x469b (h : Cursor rememberCode origin s 0x469b) :
    ∃ t, Cursor rememberCode origin t 0x469e ∧
      gpr t = setReg (gpr s) 12 (gpr s 12 + 1) := by
  obtain ⟨t,go,e⟩ := exec h 0x469e
    (inc_r64_effect_step 0x10000469b 0x49 0xc4 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x10000469b 0x49 0xc4 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 12) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 12,.flags,.rip]; simp; exact ne) rfl

theorem x469e [DataModel σ] (h : Cursor rememberCode origin s 0x469e) (rd : DataReadable s 0x1008a7744 4) :
    ∃ t, Cursor rememberCode origin t 0x46a4 ∧
      gpr t = setReg (gpr s) 0 ((memLoad s.external 0x1008a7744 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := exec h 0x46a4
    (mov_r32_m32_low_effect_step_data 0x10000469e 0 (.rip 0x8a30a0) (by decide) (by decide) (by decide))
    (mov_r32_m32_low_effect_exact_data 0x10000469e 0 (.rip 0x8a30a0) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem x46a4 (h : Cursor rememberCode origin s 0x46a4) :
    ∃ t, Cursor rememberCode origin t 0x46a8 ∧
      gpr t = setReg (gpr s) 15 (gpr s 15 + 0x4) := by
  obtain ⟨t,go,e⟩ := exec h 0x46a8
    (add_r64_imm8_effect_step 0x1000046a4 0x49 0xc7 0x4 (by decide) (by decide) (by decide))
    (add_r64_imm8_effect_exact 0x1000046a4 0x49 0xc7 0x4 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 15) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 15,.flags,.rip]; simp; exact ne) rfl

theorem x46a8 (h : Cursor rememberCode origin s 0x46a8) :
    ∃ t, Cursor rememberCode origin t 0x46ab ∧
      gpr t = gpr s ∧
      cond t 2 = decide ((gpr s 12).toNat < (gpr s 0).toNat) := by
  obtain ⟨t,go,e⟩ := exec h 0x46ab
    (cmp_r64_r64_effect_step 0x1000046a8 0x49 0xc4 (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x1000046a8 0x49 0xc4 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (gpr s 12) (gpr s 0) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_2,f,Refine.cmpSpec_CF]

theorem x46ab [DataModel σ] (h : Cursor rememberCode origin s 0x46ab) :
    ∃ t, Cursor rememberCode origin t (if cond s 2 then 0x466f else 0x46ad) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := exec h (if cond s 2 then 0x466f else 0x46ad)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000046ab)
      (jcc_rel8_effect_step 0x1000046ab 2 0xc2) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000046ab)
      (jcc_rel8_effect_exact 0x1000046ab 2 0xc2) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 2 then pcAt 0x466f else pcAt 0x46ad) = _; cases cond s 2 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x46ad [DataModel σ] [StackModel σ] (h : Cursor rememberCode origin s 0x46ad) :
    ∃ t, Cursor rememberCode origin t 0x46b1 ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := exec h 0x46b1
    (jmp_rel8_effect_step_data 0x1000046ad 0x2 (Nat.lt_of_lt_of_le (by decide) h.wide))
    (jmp_rel8_effect_exact_data 0x1000046ad 0x2 (Nat.lt_of_lt_of_le (by decide) h.wide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x46af (h : Cursor rememberCode origin s 0x46af) :
    ∃ t, Cursor rememberCode origin t 0x46b1 ∧
      gpr t = setReg (gpr s) 0 ((dword s 0 ^^^ dword s 0).setWidth 64) := by
  obtain ⟨t,go,e⟩ := exec h 0x46b1
    (xor_r32_r32_effect_step 0x1000046af 0xc0 (by decide))
    (xor_r32_r32_effect_exact 0x1000046af 0xc0 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem x46b1 (h : Cursor rememberCode origin s 0x46b1) :
    ∃ t, Cursor rememberCode origin t 0x46b4 ∧
      gpr t = setReg (gpr s) 1 (((gpr s 0 + 0x1).setWidth 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := exec h 0x46b4
    (lea_r32_effect_step 0x1000046b1 1 (.base 0 (.d8 0x1)) (by decide) (by decide) (by decide))
    (lea_r32_effect_exact 0x1000046b1 1 (.base 0 (.d8 0x1)) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem x46b4 [DataModel σ] (h : Binary.Site rememberCode s 0x46b4)
    (w : DataWritable s 0x1008a7744 4) :
    ∃ t, PutBlock s t 0x46ba 0x1008a7744 (dword s 1) := by
  refine putBlock (n := 32) h 0x46ba w (dword s 1)
    (mov_m32_r32_low_effect_step_data 0x1000046b4 1 (.rip 0x8a308a) (by decide) (by decide) (by decide))
    (mov_m32_r32_low_effect_exact_data 0x1000046b4 1 (.rip 0x8a308a) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM32R32LowEffect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM32R32LowEffect]) rfl)

theorem x46ba (h : Cursor rememberCode origin s 0x46ba) :
    ∃ t, Cursor rememberCode origin t 0x46bc ∧
      gpr t = setReg (gpr s) 0 ((dword s 0).setWidth 64) := by
  obtain ⟨t,go,e⟩ := exec h 0x46bc
    (mov_r32_r32_effect_step 0x1000046ba 0xc0 (by decide))
    (mov_r32_r32_effect_exact 0x1000046ba 0xc0 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem x46bc (h : Cursor rememberCode origin s 0x46bc) :
    ∃ t, Cursor rememberCode origin t 0x46c3 ∧
      gpr t = setReg (gpr s) 1 (0x100de7780) := by
  obtain ⟨t,go,e⟩ := exec h 0x46c3
    (lea_r64_effect_step 0x1000046bc 0x48 (by decide) 1 (.rip 0xde30bd) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x1000046bc 0x48 (by decide) 1 (.rip 0xde30bd) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem x46c3 [DataModel σ] (h : Binary.Site rememberCode s 0x46c3)
    (w : DataWritable s (gpr s 1 + (gpr s 0 <<< (2 : Nat)) + 0) 4) :
    ∃ t, PutBlock s t 0x46c6 (gpr s 1 + (gpr s 0 <<< (2 : Nat)) + 0) (dword s 3) := by
  refine putBlock (n := 32) h 0x46c6 w (dword s 3)
    (mov_m32_r32_low_effect_step_data 0x1000046c3 3 (.sib 1 (some 0) 2 .none) (by decide) (by decide) (by decide))
    (mov_m32_r32_low_effect_exact_data 0x1000046c3 3 (.sib 1 (some 0) 2 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM32R32LowEffect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM32R32LowEffect]) rfl)

theorem x46c6 (h : Cursor rememberCode origin s 0x46c6) :
    ∃ t, Cursor rememberCode origin t 0x46cc ∧
      gpr t = setReg (gpr s) 14 (((0x1 : BitVec 32)).setWidth 64) := by
  obtain ⟨t,go,e⟩ := exec h 0x46cc
    (mov_r32_imm32_rex_effect_step 0x1000046c6 0x41 0xbe (by decide) (by decide) 0x1)
    (mov_r32_imm32_rex_effect_exact 0x1000046c6 0x41 0xbe (by decide) (by decide) 0x1)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 14) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 14,.rip]; simp; exact ne) rfl

theorem x46cc (h : Cursor rememberCode origin s 0x46cc) :
    ∃ t, Cursor rememberCode origin t 0x46cf ∧
      gpr t = setReg (gpr s) 0 ((dword s 14).setWidth 64) := by
  obtain ⟨t,go,e⟩ := exec h 0x46cf
    (mov_r32_r32_rex_effect_step 0x1000046cc 0x44 0xf0 (by decide) (by decide))
    (mov_r32_r32_rex_effect_exact 0x1000046cc 0x44 0xf0 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem x46cf (h : Cursor rememberCode origin s 0x46cf) :
    ∃ t, Cursor rememberCode origin t 0x46d3 ∧
      gpr t = setReg (gpr s) 4 (gpr s 4 + 0x8) := by
  obtain ⟨t,go,e⟩ := exec h 0x46d3
    (add_r64_imm8_effect_step 0x1000046cf 0x48 0xc4 0x8 (by decide) (by decide) (by decide))
    (add_r64_imm8_effect_exact 0x1000046cf 0x48 0xc4 0x8 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 4) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 4,.flags,.rip]; simp; exact ne) rfl

open ToolsArgs (ReturnLayout SavedLayout Saving slotSP savedIndex)
variable {after : σ} {verdict : Word} [DataModel σ]

theorem rememberSave [StackModel σ] (layout : SavedLayout rememberCode s) (start : Binary.Site rememberCode s 0x45e6) :
    ∃ t, Saving rememberCode s t 0x45f3 6 ∧ gpr t 5 = slotSP s 1 := by
  have p : Saving rememberCode s s 0x45e6 0 := ⟨start,.nil _,rfl,rfl,fun _ _ _ => rfl⟩
  obtain ⟨a,pa,_⟩ := Saving.pushSlot layout p (by decide) rfl 0x45e7 1
    (push_r64_effect_step_data 0x1000045e6 0x55 (by decide))
    (push_r64_effect_exact_data 0x1000045e6 0x55 (by decide)) rfl rfl rfl
  obtain ⟨b,pb,gb⟩ := x45e7 pa.toSite.start
  have p1 := pa.setBP pb gb
  obtain ⟨t2,p2,bp2⟩ := Saving.pushSlot layout p1 (by decide)
    (p1.keep _ (by decide) (by decide)) 0x45ec 2
    (push_r64_rex_effect_step_data 0x1000045ea 0x41 0x57 (by decide) (by decide))
    (push_r64_rex_effect_exact_data 0x1000045ea 0x41 0x57 (by decide) (by decide)) rfl rfl rfl
  obtain ⟨t3,p3,bp3⟩ := Saving.pushSlot layout p2 (by decide)
    (p2.keep _ (by decide) (by decide)) 0x45ee 2
    (push_r64_rex_effect_step_data 0x1000045ec 0x41 0x56 (by decide) (by decide))
    (push_r64_rex_effect_exact_data 0x1000045ec 0x41 0x56 (by decide) (by decide)) rfl rfl rfl
  obtain ⟨t4,p4,bp4⟩ := Saving.pushSlot layout p3 (by decide)
    (p3.keep _ (by decide) (by decide)) 0x45f0 2
    (push_r64_rex_effect_step_data 0x1000045ee 0x41 0x55 (by decide) (by decide))
    (push_r64_rex_effect_exact_data 0x1000045ee 0x41 0x55 (by decide) (by decide)) rfl rfl rfl
  obtain ⟨t5,p5,bp5⟩ := Saving.pushSlot layout p4 (by decide)
    (p4.keep _ (by decide) (by decide)) 0x45f2 2
    (push_r64_rex_effect_step_data 0x1000045f0 0x41 0x54 (by decide) (by decide))
    (push_r64_rex_effect_exact_data 0x1000045f0 0x41 0x54 (by decide) (by decide)) rfl rfl rfl
  obtain ⟨t6,p6,bp6⟩ := Saving.pushSlot layout p5 (by decide)
    (p5.keep _ (by decide) (by decide)) 0x45f3 1
    (push_r64_effect_step_data 0x1000045f2 0x53 (by decide))
    (push_r64_effect_exact_data 0x1000045f2 0x53 (by decide)) rfl rfl rfl
  refine ⟨t6,p6,?_⟩
  rw [bp6,bp5,bp4,bp3,bp2,gb]; exact pa.sp

theorem rememberRestore [StackModel σ] (layout : ReturnLayout s after)
    (p6 : Exiting rememberCode s t 0x46d3 6 after verdict) : ∃ u, Back s u after verdict := by
  obtain ⟨t5,p5⟩ := Exiting.popSlot layout p6 (by decide) 0x46d4 1
    (pop_r64_effect_step_data 0x1000046d3 0x5b (by decide) (by decide))
    (pop_r64_effect_exact_data 0x1000046d3 0x5b (by decide)) rfl rfl rfl
  obtain ⟨t4,p4⟩ := Exiting.popSlot layout p5 (by decide) 0x46d6 2
    (pop_r64_rex_effect_step_data 0x1000046d4 0x41 0x5c (by decide) (by decide) (by decide))
    (pop_r64_rex_effect_exact_data 0x1000046d4 0x41 0x5c (by decide) (by decide)) rfl rfl rfl
  obtain ⟨t3,p3⟩ := Exiting.popSlot layout p4 (by decide) 0x46d8 2
    (pop_r64_rex_effect_step_data 0x1000046d6 0x41 0x5d (by decide) (by decide) (by decide))
    (pop_r64_rex_effect_exact_data 0x1000046d6 0x41 0x5d (by decide) (by decide)) rfl rfl rfl
  obtain ⟨t2,p2⟩ := Exiting.popSlot layout p3 (by decide) 0x46da 2
    (pop_r64_rex_effect_step_data 0x1000046d8 0x41 0x5e (by decide) (by decide) (by decide))
    (pop_r64_rex_effect_exact_data 0x1000046d8 0x41 0x5e (by decide) (by decide)) rfl rfl rfl
  obtain ⟨t1,p1⟩ := Exiting.popSlot layout p2 (by decide) 0x46dc 2
    (pop_r64_rex_effect_step_data 0x1000046da 0x41 0x5f (by decide) (by decide) (by decide))
    (pop_r64_rex_effect_exact_data 0x1000046da 0x41 0x5f (by decide) (by decide)) rfl rfl rfl
  obtain ⟨t0,p0⟩ := Exiting.popSlot layout p1 (by decide) 0x46dd 1
    (pop_r64_effect_step_data 0x1000046dc 0x5d (by decide) (by decide))
    (pop_r64_effect_exact_data 0x1000046dc 0x5d (by decide)) rfl rfl rfl
  exact Exiting.leave layout p0 rfl rfl

end JobChannel.HTTPS.Agent.ServiceElf.Decode
