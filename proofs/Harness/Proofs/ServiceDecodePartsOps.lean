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

def partsCode : Region := ⟨0x472c, [
    0x55,0x48,0x89,0xe5,0x41,0x57,0x41,0x56,0x41,0x55,0x41,0x54,0x53,0x48,0x83,0xec,
    0x68,0x48,0x89,0xd3,0x85,0xff,0x74,0x40,0x41,0x89,0xfc,0x89,0xf8,0x48,0x8d,0x04,
    0x80,0x4c,0x8d,0x2d,0xfc,0x2f,0x8a,0x00,0x45,0x31,0xff,0x41,0x83,0x7c,0x85,0x00,
    0x02,0x0f,0x85,0x41,0x01,0x00,0x00,0x49,0x89,0xf6,0x48,0x85,0xdb,0x74,0x28,0x41,
    0xff,0xc4,0x41,0x8b,0x4c,0x85,0x04,0xc7,0x45,0xd4,0xff,0xfd,0xf1,0xff,0x41,0x39,
    0xcc,0x75,0x23,0xe9,0x20,0x01,0x00,0x00,0x45,0x31,0xff,0x48,0x85,0xdb,0x41,0x0f,
    0x94,0xc7,0xe9,0x11,0x01,0x00,0x00,0x41,0x8b,0x4c,0x85,0x04,0x41,0xff,0xc4,0xc7,
    0x45,0xd4,0xff,0xfd,0xfd,0xff,0x41,0xbf,0x01,0x00,0x00,0x00,0x41,0x39,0xcc,0x0f,
    0x83,0xf3,0x00,0x00,0x00,0x48,0x8d,0x04,0x85,0x04,0x00,0x00,0x00,0x4c,0x01,0xe8,
    0x48,0x89,0x45,0xc8,0x31,0xc0,0x48,0x85,0xdb,0x0f,0x94,0xc0,0x89,0x45,0xd0,0x44,
    0x89,0xe7,0x48,0x8d,0xb5,0x70,0xff,0xff,0xff,0xe8,0x21,0xfc,0xff,0xff,0x85,0xc0,
    0x0f,0x84,0xbf,0x00,0x00,0x00,0x23,0x45,0xd4,0x0f,0x85,0xb6,0x00,0x00,0x00,0x8b,
    0x45,0x94,0x48,0x8d,0x04,0x80,0x41,0x83,0x7c,0x85,0x00,0x03,0x0f,0x85,0xa3,0x00,
    0x00,0x00,0x41,0x8b,0x7c,0x85,0x0c,0x48,0x8d,0x05,0x66,0x2f,0x9e,0x00,0x48,0x01,
    0xc7,0x4c,0x89,0xf6,0xe8,0xcb,0xb8,0xff,0xff,0x85,0xc0,0x0f,0x85,0x84,0x00,0x00,
    0x00,0x8b,0x7d,0xb4,0xbe,0x00,0x00,0x10,0x00,0x8b,0x55,0xd0,0xe8,0xb1,0xfe,0xff,
    0xff,0x85,0xc0,0x74,0x70,0x48,0x85,0xdb,0x74,0x50,0x8b,0x45,0xb8,0x48,0x85,0xc0,
    0x74,0x15,0x48,0x8d,0x0c,0x80,0x41,0x83,0x7c,0x8d,0x00,0x02,0x75,0x57,0xff,0xc0,
    0x41,0x3b,0x44,0x8d,0x04,0x75,0x4e,0x8b,0x45,0xbc,0x48,0x85,0xc0,0x74,0x15,0x48,
    0x8d,0x0c,0x80,0x41,0x83,0x7c,0x8d,0x00,0x02,0x75,0x3a,0xff,0xc0,0x41,0x3b,0x44,
    0x8d,0x04,0x75,0x31,0x8b,0x4d,0xb4,0x48,0x89,0xdf,0xbe,0x07,0x00,0x00,0x00,0x31,
    0xd2,0xe8,0x34,0x00,0x00,0x00,0x85,0xc0,0x74,0x1b,0x44,0x89,0xe0,0x48,0x8d,0x04,
    0x80,0x45,0x8b,0x64,0x85,0x04,0x48,0x8b,0x45,0xc8,0x44,0x3b,0x20,0x0f,0x82,0x2c,
    0xff,0xff,0xff,0xeb,0x03,0x45,0x31,0xff,0x44,0x89,0xf8,0x48,0x83,0xc4,0x68,0x5b,
    0x41,0x5c,0x41,0x5d,0x41,0x5e,0x41,0x5f,0x5d,0xc3]⟩

theorem partsFound : partsCode.found image := sectionAt (by decide +kernel)

variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u origin : X86.State σ}

theorem x472d (h : Cursor partsCode origin s 0x472d) :
    ∃ t, Cursor partsCode origin t 0x4730 ∧
      gpr t = setReg (gpr s) 5 (gpr s 4) := by
  obtain ⟨t,go,e⟩ := exec h 0x4730
    (mov_r64_r64_effect_step 0x10000472d 0x48 0xe5 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x10000472d 0x48 0xe5 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 5) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 5,.rip]; simp; exact ne) rfl

theorem x4739 (h : Cursor partsCode origin s 0x4739) :
    ∃ t, Cursor partsCode origin t 0x473d ∧
      gpr t = setReg (gpr s) 4 (gpr s 4 - 0x68) := by
  obtain ⟨t,go,e⟩ := exec h 0x473d
    (sub_r64_imm8_effect_step 0x100004739 0x48 0xec 0x68 (by decide) (by decide) (by decide))
    (sub_r64_imm8_effect_exact 0x100004739 0x48 0xec 0x68 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 4) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 4,.flags,.rip]; simp; exact ne) rfl

theorem x473d (h : Cursor partsCode origin s 0x473d) :
    ∃ t, Cursor partsCode origin t 0x4740 ∧
      gpr t = setReg (gpr s) 3 (gpr s 2) := by
  obtain ⟨t,go,e⟩ := exec h 0x4740
    (mov_r64_r64_effect_step 0x10000473d 0x48 0xd3 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x10000473d 0x48 0xd3 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 3) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 3,.rip]; simp; exact ne) rfl

theorem x4740 (h : Cursor partsCode origin s 0x4740) :
    ∃ t, Cursor partsCode origin t 0x4742 ∧
      gpr t = gpr s ∧
      cond t 4 = (dword s 7 == 0) := by
  obtain ⟨t,go,e⟩ := exec h 0x4742
    (test_r32_r32_effect_step 0x100004740 0xff (by decide))
    (test_r32_r32_effect_exact 0x100004740 0xff (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((dword s 7 &&& dword s 7) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,f,BitVec.and_self]

theorem x4742 [DataModel σ] (h : Cursor partsCode origin s 0x4742) :
    ∃ t, Cursor partsCode origin t (if cond s 4 then 0x4784 else 0x4744) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := exec h (if cond s 4 then 0x4784 else 0x4744)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100004742)
      (jcc_rel8_effect_step 0x100004742 4 0x40) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100004742)
      (jcc_rel8_effect_exact 0x100004742 4 0x40) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x4784 else pcAt 0x4744) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x4744 (h : Cursor partsCode origin s 0x4744) :
    ∃ t, Cursor partsCode origin t 0x4747 ∧
      gpr t = setReg (gpr s) 12 ((dword s 7).setWidth 64) := by
  obtain ⟨t,go,e⟩ := exec h 0x4747
    (mov_r32_r32_rex_effect_step 0x100004744 0x41 0xfc (by decide) (by decide))
    (mov_r32_r32_rex_effect_exact 0x100004744 0x41 0xfc (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 12) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 12,.rip]; simp; exact ne) rfl

theorem x4747 (h : Cursor partsCode origin s 0x4747) :
    ∃ t, Cursor partsCode origin t 0x4749 ∧
      gpr t = setReg (gpr s) 0 ((dword s 7).setWidth 64) := by
  obtain ⟨t,go,e⟩ := exec h 0x4749
    (mov_r32_r32_effect_step 0x100004747 0xf8 (by decide))
    (mov_r32_r32_effect_exact 0x100004747 0xf8 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem x4749 (h : Cursor partsCode origin s 0x4749) :
    ∃ t, Cursor partsCode origin t 0x474d ∧
      gpr t = setReg (gpr s) 0 ((gpr s 0 + (gpr s 0 <<< (2 : Nat)) + 0)) := by
  obtain ⟨t,go,e⟩ := exec h 0x474d
    (lea_r64_effect_step 0x100004749 0x48 (by decide) 0 (.sib 0 (some 0) 2 .none) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100004749 0x48 (by decide) 0 (.sib 0 (some 0) 2 .none) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem x474d (h : Cursor partsCode origin s 0x474d) :
    ∃ t, Cursor partsCode origin t 0x4754 ∧
      gpr t = setReg (gpr s) 13 (0x1008a7750) := by
  obtain ⟨t,go,e⟩ := exec h 0x4754
    (lea_r64_effect_step 0x10000474d 0x4c (by decide) 5 (.rip 0x8a2ffc) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x10000474d 0x4c (by decide) 5 (.rip 0x8a2ffc) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 13) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 13,.rip]; simp; exact ne) rfl

theorem x4754 (h : Cursor partsCode origin s 0x4754) :
    ∃ t, Cursor partsCode origin t 0x4757 ∧
      gpr t = setReg (gpr s) 15 ((dword s 15 ^^^ dword s 15).setWidth 64) := by
  obtain ⟨t,go,e⟩ := exec h 0x4757
    (xor_r32_r32_rex_effect_step 0x100004754 0x45 0xff (by decide) (by decide))
    (xor_r32_r32_rex_effect_exact 0x100004754 0x45 0xff (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 15) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 15,.flags,.rip]; simp; exact ne) rfl

theorem x4757 [DataModel σ] (h : Cursor partsCode origin s 0x4757) (rd : DataReadable s (gpr s 13 + (gpr s 0 <<< (2 : Nat)) + 0x0) 4) :
    ∃ t, Cursor partsCode origin t 0x475d ∧
      gpr t = gpr s ∧
      cond t 5 = !(memLoad s.external (gpr s 13 + (gpr s 0 <<< (2 : Nat)) + 0x0) 32 == (0x2 : BitVec 32)) := by
  obtain ⟨t,go,e⟩ := exec h 0x475d
    (cmp_m32_imm8_rex_effect_step_data 0x100004757 0x41 (by decide) (.sib 13 (some 0) 2 (.d8 0x0)) (by decide) (by decide) (by decide) 0x2)
    (cmp_m32_imm8_rex_effect_exact_data 0x100004757 0x41 (by decide) (.sib 13 (some 0) 2 (.d8 0x0)) (by decide) (by decide) (by decide) 0x2)
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (memLoad s.external (gpr s 13 + (gpr s 0 <<< (2 : Nat)) + 0x0) 32) ((0x2 : BitVec 32)) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

theorem x475d [DataModel σ] (h : Cursor partsCode origin s 0x475d) :
    ∃ t, Cursor partsCode origin t (if cond s 5 then 0x48a4 else 0x4763) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := exec h (if cond s 5 then 0x48a4 else 0x4763)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000475d)
      (jcc_rel32_effect_step 0x10000475d 5 0x141) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000475d)
      (jcc_rel32_effect_exact 0x10000475d 5 0x141) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0x48a4 else pcAt 0x4763) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x4763 (h : Cursor partsCode origin s 0x4763) :
    ∃ t, Cursor partsCode origin t 0x4766 ∧
      gpr t = setReg (gpr s) 14 (gpr s 6) := by
  obtain ⟨t,go,e⟩ := exec h 0x4766
    (mov_r64_r64_effect_step 0x100004763 0x49 0xf6 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100004763 0x49 0xf6 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 14) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 14,.rip]; simp; exact ne) rfl

theorem x4766 (h : Cursor partsCode origin s 0x4766) :
    ∃ t, Cursor partsCode origin t 0x4769 ∧
      gpr t = gpr s ∧
      cond t 4 = (gpr s 3 == 0) := by
  obtain ⟨t,go,e⟩ := exec h 0x4769
    (test_r64_r64_effect_step 0x100004766 0x48 0xdb (by decide) (by decide))
    (test_r64_r64_effect_exact 0x100004766 0x48 0xdb (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((gpr s 3 &&& gpr s 3) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,f,BitVec.and_self]

theorem x4769 [DataModel σ] (h : Cursor partsCode origin s 0x4769) :
    ∃ t, Cursor partsCode origin t (if cond s 4 then 0x4793 else 0x476b) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := exec h (if cond s 4 then 0x4793 else 0x476b)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100004769)
      (jcc_rel8_effect_step 0x100004769 4 0x28) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100004769)
      (jcc_rel8_effect_exact 0x100004769 4 0x28) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x4793 else pcAt 0x476b) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x476b (h : Cursor partsCode origin s 0x476b) :
    ∃ t, Cursor partsCode origin t 0x476e ∧
      gpr t = setReg (gpr s) 12 ((dword s 12 + 1).setWidth 64) := by
  obtain ⟨t,go,e⟩ := exec h 0x476e
    (inc_r32_rex_effect_step 0x10000476b 0x41 0xc4 (by decide) (by decide) (by decide))
    (inc_r32_rex_effect_exact 0x10000476b 0x41 0xc4 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 12) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 12,.flags,.rip]; simp; exact ne) rfl

theorem x476e [DataModel σ] (h : Cursor partsCode origin s 0x476e) (rd : DataReadable s (gpr s 13 + (gpr s 0 <<< (2 : Nat)) + 0x4) 4) :
    ∃ t, Cursor partsCode origin t 0x4773 ∧
      gpr t = setReg (gpr s) 1 ((memLoad s.external (gpr s 13 + (gpr s 0 <<< (2 : Nat)) + 0x4) 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := exec h 0x4773
    (mov_r32_m32_effect_step_data 0x10000476e 0x41 (by decide) 1 (.sib 13 (some 0) 2 (.d8 0x4)) (by decide) (by decide) (by decide))
    (mov_r32_m32_effect_exact_data 0x10000476e 0x41 (by decide) 1 (.sib 13 (some 0) 2 (.d8 0x4)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem x4773 [DataModel σ] (h : Binary.Site partsCode s 0x4773)
    (w : DataWritable s (gpr s 5 + (-44#64)) 4) :
    ∃ t, PutBlock s t 0x477a (gpr s 5 + (-44#64)) (0xfff1fdff#32) := by
  refine putBlock (n := 32) h 0x477a w (0xfff1fdff#32)
    (mov_m32_imm32_effect_step_data 0x100004773 (.base 5 (.d8 0xd4)) (by decide) (by decide) (by decide) 0xfff1fdff)
    (mov_m32_imm32_effect_exact_data 0x100004773 (.base 5 (.d8 0xd4)) (by decide) (by decide) (by decide) 0xfff1fdff)
    ⟨h.rip,w⟩ rfl rfl (by rw [movM32Imm32Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM32Imm32Effect]) rfl)

theorem x477a (h : Cursor partsCode origin s 0x477a) :
    ∃ t, Cursor partsCode origin t 0x477d ∧
      gpr t = gpr s ∧
      cond t 5 = !(dword s 12 == dword s 1) := by
  obtain ⟨t,go,e⟩ := exec h 0x477d
    (cmp_r32_r32_rex_effect_step 0x10000477a 0x41 0xcc (by decide) (by decide))
    (cmp_r32_r32_rex_effect_exact 0x10000477a 0x41 0xcc (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 12) (dword s 1) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

theorem x477d [DataModel σ] (h : Cursor partsCode origin s 0x477d) :
    ∃ t, Cursor partsCode origin t (if cond s 5 then 0x47a2 else 0x477f) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := exec h (if cond s 5 then 0x47a2 else 0x477f)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000477d)
      (jcc_rel8_effect_step 0x10000477d 5 0x23) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000477d)
      (jcc_rel8_effect_exact 0x10000477d 5 0x23) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0x47a2 else pcAt 0x477f) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x477f [DataModel σ] [StackModel σ] (h : Cursor partsCode origin s 0x477f) :
    ∃ t, Cursor partsCode origin t 0x48a4 ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := exec h 0x48a4
    (jmp_rel32_effect_step_data 0x10000477f 0x120 (Nat.lt_of_lt_of_le (by decide) h.wide))
    (jmp_rel32_effect_exact_data 0x10000477f 0x120 (Nat.lt_of_lt_of_le (by decide) h.wide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x4784 (h : Cursor partsCode origin s 0x4784) :
    ∃ t, Cursor partsCode origin t 0x4787 ∧
      gpr t = setReg (gpr s) 15 ((dword s 15 ^^^ dword s 15).setWidth 64) := by
  obtain ⟨t,go,e⟩ := exec h 0x4787
    (xor_r32_r32_rex_effect_step 0x100004784 0x45 0xff (by decide) (by decide))
    (xor_r32_r32_rex_effect_exact 0x100004784 0x45 0xff (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 15) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 15,.flags,.rip]; simp; exact ne) rfl

theorem x4787 (h : Cursor partsCode origin s 0x4787) :
    ∃ t, Cursor partsCode origin t 0x478a ∧
      gpr t = gpr s ∧
      cond t 4 = (gpr s 3 == 0) := by
  obtain ⟨t,go,e⟩ := exec h 0x478a
    (test_r64_r64_effect_step 0x100004787 0x48 0xdb (by decide) (by decide))
    (test_r64_r64_effect_exact 0x100004787 0x48 0xdb (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((gpr s 3 &&& gpr s 3) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,f,BitVec.and_self]

theorem x478a (h : Cursor partsCode origin s 0x478a) :
    ∃ t, Cursor partsCode origin t 0x478e ∧
      gpr t = setReg (gpr s) 15 (mergeGPR 8 (if cond s 4 then 1 else 0) (gpr s 15)) := by
  obtain ⟨t,go,e⟩ := exec h 0x478e
    (X86Proofs.Lift.StepEffect.atFlags fun c => (setcc_r8_rex_effect_step 0x10000478a 4 0x41 (by decide) 0xc7 (by decide) c))
    (X86Proofs.Lift.StepExact.atFlags fun c => (setcc_r8_rex_effect_exact 0x10000478a 4 0x41 (by decide) 0xc7 (by decide) c))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 15) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 15,.rip]; simp; exact ne) rfl

theorem x478e [DataModel σ] [StackModel σ] (h : Cursor partsCode origin s 0x478e) :
    ∃ t, Cursor partsCode origin t 0x48a4 ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := exec h 0x48a4
    (jmp_rel32_effect_step_data 0x10000478e 0x111 (Nat.lt_of_lt_of_le (by decide) h.wide))
    (jmp_rel32_effect_exact_data 0x10000478e 0x111 (Nat.lt_of_lt_of_le (by decide) h.wide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x4793 [DataModel σ] (h : Cursor partsCode origin s 0x4793) (rd : DataReadable s (gpr s 13 + (gpr s 0 <<< (2 : Nat)) + 0x4) 4) :
    ∃ t, Cursor partsCode origin t 0x4798 ∧
      gpr t = setReg (gpr s) 1 ((memLoad s.external (gpr s 13 + (gpr s 0 <<< (2 : Nat)) + 0x4) 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := exec h 0x4798
    (mov_r32_m32_effect_step_data 0x100004793 0x41 (by decide) 1 (.sib 13 (some 0) 2 (.d8 0x4)) (by decide) (by decide) (by decide))
    (mov_r32_m32_effect_exact_data 0x100004793 0x41 (by decide) 1 (.sib 13 (some 0) 2 (.d8 0x4)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem x4798 (h : Cursor partsCode origin s 0x4798) :
    ∃ t, Cursor partsCode origin t 0x479b ∧
      gpr t = setReg (gpr s) 12 ((dword s 12 + 1).setWidth 64) := by
  obtain ⟨t,go,e⟩ := exec h 0x479b
    (inc_r32_rex_effect_step 0x100004798 0x41 0xc4 (by decide) (by decide) (by decide))
    (inc_r32_rex_effect_exact 0x100004798 0x41 0xc4 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 12) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 12,.flags,.rip]; simp; exact ne) rfl

theorem x479b [DataModel σ] (h : Binary.Site partsCode s 0x479b)
    (w : DataWritable s (gpr s 5 + (-44#64)) 4) :
    ∃ t, PutBlock s t 0x47a2 (gpr s 5 + (-44#64)) (0xfffdfdff#32) := by
  refine putBlock (n := 32) h 0x47a2 w (0xfffdfdff#32)
    (mov_m32_imm32_effect_step_data 0x10000479b (.base 5 (.d8 0xd4)) (by decide) (by decide) (by decide) 0xfffdfdff)
    (mov_m32_imm32_effect_exact_data 0x10000479b (.base 5 (.d8 0xd4)) (by decide) (by decide) (by decide) 0xfffdfdff)
    ⟨h.rip,w⟩ rfl rfl (by rw [movM32Imm32Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM32Imm32Effect]) rfl)

theorem x47a2 (h : Cursor partsCode origin s 0x47a2) :
    ∃ t, Cursor partsCode origin t 0x47a8 ∧
      gpr t = setReg (gpr s) 15 (((0x1 : BitVec 32)).setWidth 64) := by
  obtain ⟨t,go,e⟩ := exec h 0x47a8
    (mov_r32_imm32_rex_effect_step 0x1000047a2 0x41 0xbf (by decide) (by decide) 0x1)
    (mov_r32_imm32_rex_effect_exact 0x1000047a2 0x41 0xbf (by decide) (by decide) 0x1)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 15) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 15,.rip]; simp; exact ne) rfl

theorem x47a8 (h : Cursor partsCode origin s 0x47a8) :
    ∃ t, Cursor partsCode origin t 0x47ab ∧
      gpr t = gpr s ∧
      cond t 3 = !decide ((dword s 12).toNat < (dword s 1).toNat) := by
  obtain ⟨t,go,e⟩ := exec h 0x47ab
    (cmp_r32_r32_rex_effect_step 0x1000047a8 0x41 0xcc (by decide) (by decide))
    (cmp_r32_r32_rex_effect_exact 0x1000047a8 0x41 0xcc (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 12) (dword s 1) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_3,f,Refine.cmpSpec_CF]

theorem x47ab [DataModel σ] (h : Cursor partsCode origin s 0x47ab) :
    ∃ t, Cursor partsCode origin t (if cond s 3 then 0x48a4 else 0x47b1) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := exec h (if cond s 3 then 0x48a4 else 0x47b1)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000047ab)
      (jcc_rel32_effect_step 0x1000047ab 3 0xf3) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000047ab)
      (jcc_rel32_effect_exact 0x1000047ab 3 0xf3) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 3 then pcAt 0x48a4 else pcAt 0x47b1) = _; cases cond s 3 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x47b1 (h : Cursor partsCode origin s 0x47b1) :
    ∃ t, Cursor partsCode origin t 0x47b9 ∧
      gpr t = setReg (gpr s) 0 (((gpr s 0 <<< (2 : Nat)) + 0x4)) := by
  obtain ⟨t,go,e⟩ := exec h 0x47b9
    (lea_r64_effect_step 0x1000047b1 0x48 (by decide) 0 (.abs (some 0) 2 0x4) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x1000047b1 0x48 (by decide) 0 (.abs (some 0) 2 0x4) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem x47b9 (h : Cursor partsCode origin s 0x47b9) :
    ∃ t, Cursor partsCode origin t 0x47bc ∧
      gpr t = setReg (gpr s) 0 (gpr s 0 + gpr s 13) := by
  obtain ⟨t,go,e⟩ := exec h 0x47bc
    (add_r64_r64_effect_step 0x1000047b9 0x4c 0xe8 (by decide) (by decide))
    (add_r64_r64_effect_exact 0x1000047b9 0x4c 0xe8 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem x47bc [DataModel σ] (h : Binary.Site partsCode s 0x47bc)
    (w : DataWritable s (gpr s 5 + (-56#64)) 8) :
    ∃ t, PutBlock s t 0x47c0 (gpr s 5 + (-56#64)) (gpr s 0) := by
  refine putBlock (n := 64) h 0x47c0 w (gpr s 0)
    (mov_m64_r64_effect_step_data 0x1000047bc 0x48 (by decide) 0 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x1000047bc 0x48 (by decide) 0 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM64R64Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM64R64Effect]) rfl)

theorem x47c0 (h : Cursor partsCode origin s 0x47c0) :
    ∃ t, Cursor partsCode origin t 0x47c2 ∧
      gpr t = setReg (gpr s) 0 ((dword s 0 ^^^ dword s 0).setWidth 64) := by
  obtain ⟨t,go,e⟩ := exec h 0x47c2
    (xor_r32_r32_effect_step 0x1000047c0 0xc0 (by decide))
    (xor_r32_r32_effect_exact 0x1000047c0 0xc0 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem x47c2 (h : Cursor partsCode origin s 0x47c2) :
    ∃ t, Cursor partsCode origin t 0x47c5 ∧
      gpr t = gpr s ∧
      cond t 4 = (gpr s 3 == 0) := by
  obtain ⟨t,go,e⟩ := exec h 0x47c5
    (test_r64_r64_effect_step 0x1000047c2 0x48 0xdb (by decide) (by decide))
    (test_r64_r64_effect_exact 0x1000047c2 0x48 0xdb (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((gpr s 3 &&& gpr s 3) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,f,BitVec.and_self]

theorem x47c5 (h : Cursor partsCode origin s 0x47c5) :
    ∃ t, Cursor partsCode origin t 0x47c8 ∧
      gpr t = setReg (gpr s) 0 (mergeGPR 8 (if cond s 4 then 1 else 0) (gpr s 0)) := by
  obtain ⟨t,go,e⟩ := exec h 0x47c8
    (X86Proofs.Lift.StepEffect.atFlags fun c => (setcc_r8_effect_step 0x1000047c5 4 0xc0 (by decide) (by decide) c))
    (X86Proofs.Lift.StepExact.atFlags fun c => (setcc_r8_effect_exact 0x1000047c5 4 0xc0 (by decide) (by decide) c))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem x47c8 [DataModel σ] (h : Binary.Site partsCode s 0x47c8)
    (w : DataWritable s (gpr s 5 + (-48#64)) 4) :
    ∃ t, PutBlock s t 0x47cb (gpr s 5 + (-48#64)) (dword s 0) := by
  refine putBlock (n := 32) h 0x47cb w (dword s 0)
    (mov_m32_r32_low_effect_step_data 0x1000047c8 0 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))
    (mov_m32_r32_low_effect_exact_data 0x1000047c8 0 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM32R32LowEffect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM32R32LowEffect]) rfl)

theorem x47cb (h : Cursor partsCode origin s 0x47cb) :
    ∃ t, Cursor partsCode origin t 0x47ce ∧
      gpr t = setReg (gpr s) 7 ((dword s 12).setWidth 64) := by
  obtain ⟨t,go,e⟩ := exec h 0x47ce
    (mov_r32_r32_rex_effect_step 0x1000047cb 0x44 0xe7 (by decide) (by decide))
    (mov_r32_r32_rex_effect_exact 0x1000047cb 0x44 0xe7 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem x47ce (h : Cursor partsCode origin s 0x47ce) :
    ∃ t, Cursor partsCode origin t 0x47d5 ∧
      gpr t = setReg (gpr s) 6 ((gpr s 5 + (-144#64))) := by
  obtain ⟨t,go,e⟩ := exec h 0x47d5
    (lea_r64_effect_step 0x1000047ce 0x48 (by decide) 6 (.base 5 (.d32 0xffffff70)) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x1000047ce 0x48 (by decide) 6 (.base 5 (.d32 0xffffff70)) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem x47d5 [DataModel σ] [StackModel σ] (h : Binary.Site partsCode s 0x47d5)
    (w : DataWritable s (pushAddr s) 8) : ∃ t, Pushed s t 0x43fb (pcAt 0x47da) :=
  h.direct w 0x43fb 0x47da 0xfffffc21 rfl rfl rfl rfl (by decide)

theorem x47da (h : Cursor partsCode origin s 0x47da) :
    ∃ t, Cursor partsCode origin t 0x47dc ∧
      gpr t = gpr s ∧
      cond t 4 = (dword s 0 == 0) := by
  obtain ⟨t,go,e⟩ := exec h 0x47dc
    (test_r32_r32_effect_step 0x1000047da 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x1000047da 0xc0 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((dword s 0 &&& dword s 0) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,f,BitVec.and_self]

theorem x47dc [DataModel σ] (h : Cursor partsCode origin s 0x47dc) :
    ∃ t, Cursor partsCode origin t (if cond s 4 then 0x48a1 else 0x47e2) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := exec h (if cond s 4 then 0x48a1 else 0x47e2)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000047dc)
      (jcc_rel32_effect_step 0x1000047dc 4 0xbf) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000047dc)
      (jcc_rel32_effect_exact 0x1000047dc 4 0xbf) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x48a1 else pcAt 0x47e2) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x47e2 [DataModel σ] (h : Cursor partsCode origin s 0x47e2) (rd : DataReadable s (gpr s 5 + (-44#64)) 4) :
    ∃ t, Cursor partsCode origin t 0x47e5 ∧
      gpr t = setReg (gpr s) 0 ((dword s 0 &&& memLoad s.external (gpr s 5 + (-44#64)) 32).setWidth 64) ∧
      cond t 5 = !((dword s 0 &&& memLoad s.external (gpr s 5 + (-44#64)) 32) == 0) := by
  obtain ⟨t,go,e⟩ := exec h 0x47e5
    (and_r32_m32_effect_step_data 0x1000047e2 0 (.base 5 (.d8 0xd4)) (by decide) (by decide) (by decide))
    (and_r32_m32_effect_exact_data 0x1000047e2 0 (.base 5 (.d8 0xd4)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · refine written (t := t) (s := s) (d := 0) e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl
  · have f : (CoreTransfer.status t).ZF =
        ((dword s 0 &&& memLoad s.external (gpr s 5 + (-44#64)) 32) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_5,f]

theorem x47e5 [DataModel σ] (h : Cursor partsCode origin s 0x47e5) :
    ∃ t, Cursor partsCode origin t (if cond s 5 then 0x48a1 else 0x47eb) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := exec h (if cond s 5 then 0x48a1 else 0x47eb)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000047e5)
      (jcc_rel32_effect_step 0x1000047e5 5 0xb6) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000047e5)
      (jcc_rel32_effect_exact 0x1000047e5 5 0xb6) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0x48a1 else pcAt 0x47eb) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x47eb [DataModel σ] (h : Cursor partsCode origin s 0x47eb) (rd : DataReadable s (gpr s 5 + (-108#64)) 4) :
    ∃ t, Cursor partsCode origin t 0x47ee ∧
      gpr t = setReg (gpr s) 0 ((memLoad s.external (gpr s 5 + (-108#64)) 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := exec h 0x47ee
    (mov_r32_m32_low_effect_step_data 0x1000047eb 0 (.base 5 (.d8 0x94)) (by decide) (by decide) (by decide))
    (mov_r32_m32_low_effect_exact_data 0x1000047eb 0 (.base 5 (.d8 0x94)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem x47ee (h : Cursor partsCode origin s 0x47ee) :
    ∃ t, Cursor partsCode origin t 0x47f2 ∧
      gpr t = setReg (gpr s) 0 ((gpr s 0 + (gpr s 0 <<< (2 : Nat)) + 0)) := by
  obtain ⟨t,go,e⟩ := exec h 0x47f2
    (lea_r64_effect_step 0x1000047ee 0x48 (by decide) 0 (.sib 0 (some 0) 2 .none) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x1000047ee 0x48 (by decide) 0 (.sib 0 (some 0) 2 .none) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem x47f2 [DataModel σ] (h : Cursor partsCode origin s 0x47f2) (rd : DataReadable s (gpr s 13 + (gpr s 0 <<< (2 : Nat)) + 0x0) 4) :
    ∃ t, Cursor partsCode origin t 0x47f8 ∧
      gpr t = gpr s ∧
      cond t 5 = !(memLoad s.external (gpr s 13 + (gpr s 0 <<< (2 : Nat)) + 0x0) 32 == (0x3 : BitVec 32)) := by
  obtain ⟨t,go,e⟩ := exec h 0x47f8
    (cmp_m32_imm8_rex_effect_step_data 0x1000047f2 0x41 (by decide) (.sib 13 (some 0) 2 (.d8 0x0)) (by decide) (by decide) (by decide) 0x3)
    (cmp_m32_imm8_rex_effect_exact_data 0x1000047f2 0x41 (by decide) (.sib 13 (some 0) 2 (.d8 0x0)) (by decide) (by decide) (by decide) 0x3)
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (memLoad s.external (gpr s 13 + (gpr s 0 <<< (2 : Nat)) + 0x0) 32) ((0x3 : BitVec 32)) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

theorem x47f8 [DataModel σ] (h : Cursor partsCode origin s 0x47f8) :
    ∃ t, Cursor partsCode origin t (if cond s 5 then 0x48a1 else 0x47fe) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := exec h (if cond s 5 then 0x48a1 else 0x47fe)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000047f8)
      (jcc_rel32_effect_step 0x1000047f8 5 0xa3) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000047f8)
      (jcc_rel32_effect_exact 0x1000047f8 5 0xa3) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0x48a1 else pcAt 0x47fe) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x47fe [DataModel σ] (h : Cursor partsCode origin s 0x47fe) (rd : DataReadable s (gpr s 13 + (gpr s 0 <<< (2 : Nat)) + 0xc) 4) :
    ∃ t, Cursor partsCode origin t 0x4803 ∧
      gpr t = setReg (gpr s) 7 ((memLoad s.external (gpr s 13 + (gpr s 0 <<< (2 : Nat)) + 0xc) 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := exec h 0x4803
    (mov_r32_m32_effect_step_data 0x1000047fe 0x41 (by decide) 7 (.sib 13 (some 0) 2 (.d8 0xc)) (by decide) (by decide) (by decide))
    (mov_r32_m32_effect_exact_data 0x1000047fe 0x41 (by decide) 7 (.sib 13 (some 0) 2 (.d8 0xc)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem x4803 (h : Cursor partsCode origin s 0x4803) :
    ∃ t, Cursor partsCode origin t 0x480a ∧
      gpr t = setReg (gpr s) 0 (0x1009e7770) := by
  obtain ⟨t,go,e⟩ := exec h 0x480a
    (lea_r64_effect_step 0x100004803 0x48 (by decide) 0 (.rip 0x9e2f66) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100004803 0x48 (by decide) 0 (.rip 0x9e2f66) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem x480a (h : Cursor partsCode origin s 0x480a) :
    ∃ t, Cursor partsCode origin t 0x480d ∧
      gpr t = setReg (gpr s) 7 (gpr s 7 + gpr s 0) := by
  obtain ⟨t,go,e⟩ := exec h 0x480d
    (add_r64_r64_effect_step 0x10000480a 0x48 0xc7 (by decide) (by decide))
    (add_r64_r64_effect_exact 0x10000480a 0x48 0xc7 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.flags,.rip]; simp; exact ne) rfl

theorem x480d (h : Cursor partsCode origin s 0x480d) :
    ∃ t, Cursor partsCode origin t 0x4810 ∧
      gpr t = setReg (gpr s) 6 (gpr s 14) := by
  obtain ⟨t,go,e⟩ := exec h 0x4810
    (mov_r64_r64_effect_step 0x10000480d 0x4c 0xf6 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x10000480d 0x4c 0xf6 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem x4810 [DataModel σ] [StackModel σ] (h : Binary.Site partsCode s 0x4810)
    (w : DataWritable s (pushAddr s) 8) : ∃ t, Pushed s t 0xe0 (pcAt 0x4815) :=
  h.direct w 0xe0 0x4815 0xffffb8cb rfl rfl rfl rfl (by decide)

theorem x4815 (h : Cursor partsCode origin s 0x4815) :
    ∃ t, Cursor partsCode origin t 0x4817 ∧
      gpr t = gpr s ∧
      cond t 5 = !(dword s 0 == 0) := by
  obtain ⟨t,go,e⟩ := exec h 0x4817
    (test_r32_r32_effect_step 0x100004815 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x100004815 0xc0 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((dword s 0 &&& dword s 0) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_5,f,BitVec.and_self]

theorem x4817 [DataModel σ] (h : Cursor partsCode origin s 0x4817) :
    ∃ t, Cursor partsCode origin t (if cond s 5 then 0x48a1 else 0x481d) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := exec h (if cond s 5 then 0x48a1 else 0x481d)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100004817)
      (jcc_rel32_effect_step 0x100004817 5 0x84) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100004817)
      (jcc_rel32_effect_exact 0x100004817 5 0x84) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0x48a1 else pcAt 0x481d) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x481d [DataModel σ] (h : Cursor partsCode origin s 0x481d) (rd : DataReadable s (gpr s 5 + (-76#64)) 4) :
    ∃ t, Cursor partsCode origin t 0x4820 ∧
      gpr t = setReg (gpr s) 7 ((memLoad s.external (gpr s 5 + (-76#64)) 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := exec h 0x4820
    (mov_r32_m32_low_effect_step_data 0x10000481d 7 (.base 5 (.d8 0xb4)) (by decide) (by decide) (by decide))
    (mov_r32_m32_low_effect_exact_data 0x10000481d 7 (.base 5 (.d8 0xb4)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem x4820 (h : Cursor partsCode origin s 0x4820) :
    ∃ t, Cursor partsCode origin t 0x4825 ∧
      gpr t = setReg (gpr s) 6 (((0x100000 : BitVec 32)).setWidth 64) := by
  obtain ⟨t,go,e⟩ := exec h 0x4825
    (mov_r32_imm32_effect_step 0x100004820 0xbe (by decide) 0x100000)
    (mov_r32_imm32_effect_exact 0x100004820 0xbe (by decide) 0x100000)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem x4825 [DataModel σ] (h : Cursor partsCode origin s 0x4825) (rd : DataReadable s (gpr s 5 + (-48#64)) 4) :
    ∃ t, Cursor partsCode origin t 0x4828 ∧
      gpr t = setReg (gpr s) 2 ((memLoad s.external (gpr s 5 + (-48#64)) 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := exec h 0x4828
    (mov_r32_m32_low_effect_step_data 0x100004825 2 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))
    (mov_r32_m32_low_effect_exact_data 0x100004825 2 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem x4828 [DataModel σ] [StackModel σ] (h : Binary.Site partsCode s 0x4828)
    (w : DataWritable s (pushAddr s) 8) : ∃ t, Pushed s t 0x46de (pcAt 0x482d) :=
  h.direct w 0x46de 0x482d 0xfffffeb1 rfl rfl rfl rfl (by decide)

theorem x482d (h : Cursor partsCode origin s 0x482d) :
    ∃ t, Cursor partsCode origin t 0x482f ∧
      gpr t = gpr s ∧
      cond t 4 = (dword s 0 == 0) := by
  obtain ⟨t,go,e⟩ := exec h 0x482f
    (test_r32_r32_effect_step 0x10000482d 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x10000482d 0xc0 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((dword s 0 &&& dword s 0) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,f,BitVec.and_self]

theorem x482f [DataModel σ] (h : Cursor partsCode origin s 0x482f) :
    ∃ t, Cursor partsCode origin t (if cond s 4 then 0x48a1 else 0x4831) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := exec h (if cond s 4 then 0x48a1 else 0x4831)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000482f)
      (jcc_rel8_effect_step 0x10000482f 4 0x70) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000482f)
      (jcc_rel8_effect_exact 0x10000482f 4 0x70) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x48a1 else pcAt 0x4831) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x4831 (h : Cursor partsCode origin s 0x4831) :
    ∃ t, Cursor partsCode origin t 0x4834 ∧
      gpr t = gpr s ∧
      cond t 4 = (gpr s 3 == 0) := by
  obtain ⟨t,go,e⟩ := exec h 0x4834
    (test_r64_r64_effect_step 0x100004831 0x48 0xdb (by decide) (by decide))
    (test_r64_r64_effect_exact 0x100004831 0x48 0xdb (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((gpr s 3 &&& gpr s 3) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,f,BitVec.and_self]

theorem x4834 [DataModel σ] (h : Cursor partsCode origin s 0x4834) :
    ∃ t, Cursor partsCode origin t (if cond s 4 then 0x4886 else 0x4836) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := exec h (if cond s 4 then 0x4886 else 0x4836)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100004834)
      (jcc_rel8_effect_step 0x100004834 4 0x50) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100004834)
      (jcc_rel8_effect_exact 0x100004834 4 0x50) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x4886 else pcAt 0x4836) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x4836 [DataModel σ] (h : Cursor partsCode origin s 0x4836) (rd : DataReadable s (gpr s 5 + (-72#64)) 4) :
    ∃ t, Cursor partsCode origin t 0x4839 ∧
      gpr t = setReg (gpr s) 0 ((memLoad s.external (gpr s 5 + (-72#64)) 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := exec h 0x4839
    (mov_r32_m32_low_effect_step_data 0x100004836 0 (.base 5 (.d8 0xb8)) (by decide) (by decide) (by decide))
    (mov_r32_m32_low_effect_exact_data 0x100004836 0 (.base 5 (.d8 0xb8)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem x4839 (h : Cursor partsCode origin s 0x4839) :
    ∃ t, Cursor partsCode origin t 0x483c ∧
      gpr t = gpr s ∧
      cond t 4 = (gpr s 0 == 0) := by
  obtain ⟨t,go,e⟩ := exec h 0x483c
    (test_r64_r64_effect_step 0x100004839 0x48 0xc0 (by decide) (by decide))
    (test_r64_r64_effect_exact 0x100004839 0x48 0xc0 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((gpr s 0 &&& gpr s 0) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,f,BitVec.and_self]

theorem x483c [DataModel σ] (h : Cursor partsCode origin s 0x483c) :
    ∃ t, Cursor partsCode origin t (if cond s 4 then 0x4853 else 0x483e) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := exec h (if cond s 4 then 0x4853 else 0x483e)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000483c)
      (jcc_rel8_effect_step 0x10000483c 4 0x15) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000483c)
      (jcc_rel8_effect_exact 0x10000483c 4 0x15) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x4853 else pcAt 0x483e) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x483e (h : Cursor partsCode origin s 0x483e) :
    ∃ t, Cursor partsCode origin t 0x4842 ∧
      gpr t = setReg (gpr s) 1 ((gpr s 0 + (gpr s 0 <<< (2 : Nat)) + 0)) := by
  obtain ⟨t,go,e⟩ := exec h 0x4842
    (lea_r64_effect_step 0x10000483e 0x48 (by decide) 1 (.sib 0 (some 0) 2 .none) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x10000483e 0x48 (by decide) 1 (.sib 0 (some 0) 2 .none) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem x4842 [DataModel σ] (h : Cursor partsCode origin s 0x4842) (rd : DataReadable s (gpr s 13 + (gpr s 1 <<< (2 : Nat)) + 0x0) 4) :
    ∃ t, Cursor partsCode origin t 0x4848 ∧
      gpr t = gpr s ∧
      cond t 5 = !(memLoad s.external (gpr s 13 + (gpr s 1 <<< (2 : Nat)) + 0x0) 32 == (0x2 : BitVec 32)) := by
  obtain ⟨t,go,e⟩ := exec h 0x4848
    (cmp_m32_imm8_rex_effect_step_data 0x100004842 0x41 (by decide) (.sib 13 (some 1) 2 (.d8 0x0)) (by decide) (by decide) (by decide) 0x2)
    (cmp_m32_imm8_rex_effect_exact_data 0x100004842 0x41 (by decide) (.sib 13 (some 1) 2 (.d8 0x0)) (by decide) (by decide) (by decide) 0x2)
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (memLoad s.external (gpr s 13 + (gpr s 1 <<< (2 : Nat)) + 0x0) 32) ((0x2 : BitVec 32)) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

theorem x4848 [DataModel σ] (h : Cursor partsCode origin s 0x4848) :
    ∃ t, Cursor partsCode origin t (if cond s 5 then 0x48a1 else 0x484a) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := exec h (if cond s 5 then 0x48a1 else 0x484a)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100004848)
      (jcc_rel8_effect_step 0x100004848 5 0x57) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100004848)
      (jcc_rel8_effect_exact 0x100004848 5 0x57) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0x48a1 else pcAt 0x484a) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x484a (h : Cursor partsCode origin s 0x484a) :
    ∃ t, Cursor partsCode origin t 0x484c ∧
      gpr t = setReg (gpr s) 0 ((dword s 0 + 1).setWidth 64) := by
  obtain ⟨t,go,e⟩ := exec h 0x484c
    (inc_r32_effect_step 0x10000484a 0xc0 (by decide) (by decide))
    (inc_r32_effect_exact 0x10000484a 0xc0 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem x484c [DataModel σ] (h : Cursor partsCode origin s 0x484c) (rd : DataReadable s (gpr s 13 + (gpr s 1 <<< (2 : Nat)) + 0x4) 4) :
    ∃ t, Cursor partsCode origin t 0x4851 ∧
      gpr t = gpr s ∧
      cond t 5 = !(dword s 0 == memLoad s.external (gpr s 13 + (gpr s 1 <<< (2 : Nat)) + 0x4) 32) := by
  obtain ⟨t,go,e⟩ := exec h 0x4851
    (cmp_r32_m32_rex_effect_step_data 0x10000484c 0x41 (by decide) 0 (.sib 13 (some 1) 2 (.d8 0x4)) (by decide) (by decide) (by decide))
    (cmp_r32_m32_rex_effect_exact_data 0x10000484c 0x41 (by decide) 0 (.sib 13 (some 1) 2 (.d8 0x4)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 0) (memLoad s.external (gpr s 13 + (gpr s 1 <<< (2 : Nat)) + 0x4) 32) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

theorem x4851 [DataModel σ] (h : Cursor partsCode origin s 0x4851) :
    ∃ t, Cursor partsCode origin t (if cond s 5 then 0x48a1 else 0x4853) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := exec h (if cond s 5 then 0x48a1 else 0x4853)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100004851)
      (jcc_rel8_effect_step 0x100004851 5 0x4e) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100004851)
      (jcc_rel8_effect_exact 0x100004851 5 0x4e) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0x48a1 else pcAt 0x4853) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x4853 [DataModel σ] (h : Cursor partsCode origin s 0x4853) (rd : DataReadable s (gpr s 5 + (-68#64)) 4) :
    ∃ t, Cursor partsCode origin t 0x4856 ∧
      gpr t = setReg (gpr s) 0 ((memLoad s.external (gpr s 5 + (-68#64)) 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := exec h 0x4856
    (mov_r32_m32_low_effect_step_data 0x100004853 0 (.base 5 (.d8 0xbc)) (by decide) (by decide) (by decide))
    (mov_r32_m32_low_effect_exact_data 0x100004853 0 (.base 5 (.d8 0xbc)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem x4856 (h : Cursor partsCode origin s 0x4856) :
    ∃ t, Cursor partsCode origin t 0x4859 ∧
      gpr t = gpr s ∧
      cond t 4 = (gpr s 0 == 0) := by
  obtain ⟨t,go,e⟩ := exec h 0x4859
    (test_r64_r64_effect_step 0x100004856 0x48 0xc0 (by decide) (by decide))
    (test_r64_r64_effect_exact 0x100004856 0x48 0xc0 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((gpr s 0 &&& gpr s 0) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,f,BitVec.and_self]

theorem x4859 [DataModel σ] (h : Cursor partsCode origin s 0x4859) :
    ∃ t, Cursor partsCode origin t (if cond s 4 then 0x4870 else 0x485b) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := exec h (if cond s 4 then 0x4870 else 0x485b)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100004859)
      (jcc_rel8_effect_step 0x100004859 4 0x15) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100004859)
      (jcc_rel8_effect_exact 0x100004859 4 0x15) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x4870 else pcAt 0x485b) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x485b (h : Cursor partsCode origin s 0x485b) :
    ∃ t, Cursor partsCode origin t 0x485f ∧
      gpr t = setReg (gpr s) 1 ((gpr s 0 + (gpr s 0 <<< (2 : Nat)) + 0)) := by
  obtain ⟨t,go,e⟩ := exec h 0x485f
    (lea_r64_effect_step 0x10000485b 0x48 (by decide) 1 (.sib 0 (some 0) 2 .none) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x10000485b 0x48 (by decide) 1 (.sib 0 (some 0) 2 .none) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem x485f [DataModel σ] (h : Cursor partsCode origin s 0x485f) (rd : DataReadable s (gpr s 13 + (gpr s 1 <<< (2 : Nat)) + 0x0) 4) :
    ∃ t, Cursor partsCode origin t 0x4865 ∧
      gpr t = gpr s ∧
      cond t 5 = !(memLoad s.external (gpr s 13 + (gpr s 1 <<< (2 : Nat)) + 0x0) 32 == (0x2 : BitVec 32)) := by
  obtain ⟨t,go,e⟩ := exec h 0x4865
    (cmp_m32_imm8_rex_effect_step_data 0x10000485f 0x41 (by decide) (.sib 13 (some 1) 2 (.d8 0x0)) (by decide) (by decide) (by decide) 0x2)
    (cmp_m32_imm8_rex_effect_exact_data 0x10000485f 0x41 (by decide) (.sib 13 (some 1) 2 (.d8 0x0)) (by decide) (by decide) (by decide) 0x2)
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (memLoad s.external (gpr s 13 + (gpr s 1 <<< (2 : Nat)) + 0x0) 32) ((0x2 : BitVec 32)) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

theorem x4865 [DataModel σ] (h : Cursor partsCode origin s 0x4865) :
    ∃ t, Cursor partsCode origin t (if cond s 5 then 0x48a1 else 0x4867) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := exec h (if cond s 5 then 0x48a1 else 0x4867)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100004865)
      (jcc_rel8_effect_step 0x100004865 5 0x3a) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100004865)
      (jcc_rel8_effect_exact 0x100004865 5 0x3a) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0x48a1 else pcAt 0x4867) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x4867 (h : Cursor partsCode origin s 0x4867) :
    ∃ t, Cursor partsCode origin t 0x4869 ∧
      gpr t = setReg (gpr s) 0 ((dword s 0 + 1).setWidth 64) := by
  obtain ⟨t,go,e⟩ := exec h 0x4869
    (inc_r32_effect_step 0x100004867 0xc0 (by decide) (by decide))
    (inc_r32_effect_exact 0x100004867 0xc0 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem x4869 [DataModel σ] (h : Cursor partsCode origin s 0x4869) (rd : DataReadable s (gpr s 13 + (gpr s 1 <<< (2 : Nat)) + 0x4) 4) :
    ∃ t, Cursor partsCode origin t 0x486e ∧
      gpr t = gpr s ∧
      cond t 5 = !(dword s 0 == memLoad s.external (gpr s 13 + (gpr s 1 <<< (2 : Nat)) + 0x4) 32) := by
  obtain ⟨t,go,e⟩ := exec h 0x486e
    (cmp_r32_m32_rex_effect_step_data 0x100004869 0x41 (by decide) 0 (.sib 13 (some 1) 2 (.d8 0x4)) (by decide) (by decide) (by decide))
    (cmp_r32_m32_rex_effect_exact_data 0x100004869 0x41 (by decide) 0 (.sib 13 (some 1) 2 (.d8 0x4)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 0) (memLoad s.external (gpr s 13 + (gpr s 1 <<< (2 : Nat)) + 0x4) 32) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

theorem x486e [DataModel σ] (h : Cursor partsCode origin s 0x486e) :
    ∃ t, Cursor partsCode origin t (if cond s 5 then 0x48a1 else 0x4870) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := exec h (if cond s 5 then 0x48a1 else 0x4870)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000486e)
      (jcc_rel8_effect_step 0x10000486e 5 0x31) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000486e)
      (jcc_rel8_effect_exact 0x10000486e 5 0x31) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0x48a1 else pcAt 0x4870) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x4870 [DataModel σ] (h : Cursor partsCode origin s 0x4870) (rd : DataReadable s (gpr s 5 + (-76#64)) 4) :
    ∃ t, Cursor partsCode origin t 0x4873 ∧
      gpr t = setReg (gpr s) 1 ((memLoad s.external (gpr s 5 + (-76#64)) 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := exec h 0x4873
    (mov_r32_m32_low_effect_step_data 0x100004870 1 (.base 5 (.d8 0xb4)) (by decide) (by decide) (by decide))
    (mov_r32_m32_low_effect_exact_data 0x100004870 1 (.base 5 (.d8 0xb4)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem x4873 (h : Cursor partsCode origin s 0x4873) :
    ∃ t, Cursor partsCode origin t 0x4876 ∧
      gpr t = setReg (gpr s) 7 (gpr s 3) := by
  obtain ⟨t,go,e⟩ := exec h 0x4876
    (mov_r64_r64_effect_step 0x100004873 0x48 0xdf (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100004873 0x48 0xdf (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem x4876 (h : Cursor partsCode origin s 0x4876) :
    ∃ t, Cursor partsCode origin t 0x487b ∧
      gpr t = setReg (gpr s) 6 (((0x7 : BitVec 32)).setWidth 64) := by
  obtain ⟨t,go,e⟩ := exec h 0x487b
    (mov_r32_imm32_effect_step 0x100004876 0xbe (by decide) 0x7)
    (mov_r32_imm32_effect_exact 0x100004876 0xbe (by decide) 0x7)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem x487b (h : Cursor partsCode origin s 0x487b) :
    ∃ t, Cursor partsCode origin t 0x487d ∧
      gpr t = setReg (gpr s) 2 ((dword s 2 ^^^ dword s 2).setWidth 64) := by
  obtain ⟨t,go,e⟩ := exec h 0x487d
    (xor_r32_r32_effect_step 0x10000487b 0xd2 (by decide))
    (xor_r32_r32_effect_exact 0x10000487b 0xd2 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.flags,.rip]; simp; exact ne) rfl

theorem x487d [DataModel σ] [StackModel σ] (h : Binary.Site partsCode s 0x487d)
    (w : DataWritable s (pushAddr s) 8) : ∃ t, Pushed s t 0x48b6 (pcAt 0x4882) :=
  h.direct w 0x48b6 0x4882 0x34 rfl rfl rfl rfl (by decide)

theorem x4882 (h : Cursor partsCode origin s 0x4882) :
    ∃ t, Cursor partsCode origin t 0x4884 ∧
      gpr t = gpr s ∧
      cond t 4 = (dword s 0 == 0) := by
  obtain ⟨t,go,e⟩ := exec h 0x4884
    (test_r32_r32_effect_step 0x100004882 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x100004882 0xc0 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((dword s 0 &&& dword s 0) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,f,BitVec.and_self]

theorem x4884 [DataModel σ] (h : Cursor partsCode origin s 0x4884) :
    ∃ t, Cursor partsCode origin t (if cond s 4 then 0x48a1 else 0x4886) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := exec h (if cond s 4 then 0x48a1 else 0x4886)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100004884)
      (jcc_rel8_effect_step 0x100004884 4 0x1b) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100004884)
      (jcc_rel8_effect_exact 0x100004884 4 0x1b) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x48a1 else pcAt 0x4886) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x4886 (h : Cursor partsCode origin s 0x4886) :
    ∃ t, Cursor partsCode origin t 0x4889 ∧
      gpr t = setReg (gpr s) 0 ((dword s 12).setWidth 64) := by
  obtain ⟨t,go,e⟩ := exec h 0x4889
    (mov_r32_r32_rex_effect_step 0x100004886 0x44 0xe0 (by decide) (by decide))
    (mov_r32_r32_rex_effect_exact 0x100004886 0x44 0xe0 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem x4889 (h : Cursor partsCode origin s 0x4889) :
    ∃ t, Cursor partsCode origin t 0x488d ∧
      gpr t = setReg (gpr s) 0 ((gpr s 0 + (gpr s 0 <<< (2 : Nat)) + 0)) := by
  obtain ⟨t,go,e⟩ := exec h 0x488d
    (lea_r64_effect_step 0x100004889 0x48 (by decide) 0 (.sib 0 (some 0) 2 .none) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100004889 0x48 (by decide) 0 (.sib 0 (some 0) 2 .none) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem x488d [DataModel σ] (h : Cursor partsCode origin s 0x488d) (rd : DataReadable s (gpr s 13 + (gpr s 0 <<< (2 : Nat)) + 0x4) 4) :
    ∃ t, Cursor partsCode origin t 0x4892 ∧
      gpr t = setReg (gpr s) 12 ((memLoad s.external (gpr s 13 + (gpr s 0 <<< (2 : Nat)) + 0x4) 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := exec h 0x4892
    (mov_r32_m32_effect_step_data 0x10000488d 0x45 (by decide) 4 (.sib 13 (some 0) 2 (.d8 0x4)) (by decide) (by decide) (by decide))
    (mov_r32_m32_effect_exact_data 0x10000488d 0x45 (by decide) 4 (.sib 13 (some 0) 2 (.d8 0x4)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 12) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 12,.rip]; simp; exact ne) rfl

theorem x4892 [DataModel σ] (h : Cursor partsCode origin s 0x4892) (rd : DataReadable s (gpr s 5 + (-56#64)) 8) :
    ∃ t, Cursor partsCode origin t 0x4896 ∧
      gpr t = setReg (gpr s) 0 (memLoad s.external (gpr s 5 + (-56#64)) 64) := by
  obtain ⟨t,go,e⟩ := exec h 0x4896
    (mov_r64_m64_effect_step_data 0x100004892 0x48 (by decide) 0 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x100004892 0x48 (by decide) 0 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem x4896 [DataModel σ] (h : Cursor partsCode origin s 0x4896) (rd : DataReadable s (gpr s 0 + 0) 4) :
    ∃ t, Cursor partsCode origin t 0x4899 ∧
      gpr t = gpr s ∧
      cond t 2 = decide ((dword s 12).toNat < (memLoad s.external (gpr s 0 + 0) 32).toNat) := by
  obtain ⟨t,go,e⟩ := exec h 0x4899
    (cmp_r32_m32_rex_effect_step_data 0x100004896 0x44 (by decide) 4 (.base 0 .none) (by decide) (by decide) (by decide))
    (cmp_r32_m32_rex_effect_exact_data 0x100004896 0x44 (by decide) 4 (.base 0 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 12) (memLoad s.external (gpr s 0 + 0) 32) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_2,f,Refine.cmpSpec_CF]

theorem x4899 [DataModel σ] (h : Cursor partsCode origin s 0x4899) :
    ∃ t, Cursor partsCode origin t (if cond s 2 then 0x47cb else 0x489f) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := exec h (if cond s 2 then 0x47cb else 0x489f)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100004899)
      (jcc_rel32_effect_step 0x100004899 2 0xffffff2c) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100004899)
      (jcc_rel32_effect_exact 0x100004899 2 0xffffff2c) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 2 then pcAt 0x47cb else pcAt 0x489f) = _; cases cond s 2 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x489f [DataModel σ] [StackModel σ] (h : Cursor partsCode origin s 0x489f) :
    ∃ t, Cursor partsCode origin t 0x48a4 ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := exec h 0x48a4
    (jmp_rel8_effect_step_data 0x10000489f 0x3 (Nat.lt_of_lt_of_le (by decide) h.wide))
    (jmp_rel8_effect_exact_data 0x10000489f 0x3 (Nat.lt_of_lt_of_le (by decide) h.wide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x48a1 (h : Cursor partsCode origin s 0x48a1) :
    ∃ t, Cursor partsCode origin t 0x48a4 ∧
      gpr t = setReg (gpr s) 15 ((dword s 15 ^^^ dword s 15).setWidth 64) := by
  obtain ⟨t,go,e⟩ := exec h 0x48a4
    (xor_r32_r32_rex_effect_step 0x1000048a1 0x45 0xff (by decide) (by decide))
    (xor_r32_r32_rex_effect_exact 0x1000048a1 0x45 0xff (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 15) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 15,.flags,.rip]; simp; exact ne) rfl

theorem x48a4 (h : Cursor partsCode origin s 0x48a4) :
    ∃ t, Cursor partsCode origin t 0x48a7 ∧
      gpr t = setReg (gpr s) 0 ((dword s 15).setWidth 64) := by
  obtain ⟨t,go,e⟩ := exec h 0x48a7
    (mov_r32_r32_rex_effect_step 0x1000048a4 0x44 0xf8 (by decide) (by decide))
    (mov_r32_r32_rex_effect_exact 0x1000048a4 0x44 0xf8 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem x48a7 (h : Cursor partsCode origin s 0x48a7) :
    ∃ t, Cursor partsCode origin t 0x48ab ∧
      gpr t = setReg (gpr s) 4 (gpr s 4 + 0x68) := by
  obtain ⟨t,go,e⟩ := exec h 0x48ab
    (add_r64_imm8_effect_step 0x1000048a7 0x48 0xc4 0x68 (by decide) (by decide) (by decide))
    (add_r64_imm8_effect_exact 0x1000048a7 0x48 0xc4 0x68 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 4) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 4,.flags,.rip]; simp; exact ne) rfl

open ToolsArgs (ReturnLayout SavedLayout Saving slotSP savedIndex)
variable {after : σ} {verdict : Word} [DataModel σ]

theorem partsSave [StackModel σ] (layout : SavedLayout partsCode s) (start : Binary.Site partsCode s 0x472c) :
    ∃ t, Saving partsCode s t 0x4739 6 ∧ gpr t 5 = slotSP s 1 := by
  have p : Saving partsCode s s 0x472c 0 := ⟨start,.nil _,rfl,rfl,fun _ _ _ => rfl⟩
  obtain ⟨a,pa,_⟩ := Saving.pushSlot layout p (by decide) rfl 0x472d 1
    (push_r64_effect_step_data 0x10000472c 0x55 (by decide))
    (push_r64_effect_exact_data 0x10000472c 0x55 (by decide)) rfl rfl rfl
  obtain ⟨b,pb,gb⟩ := x472d pa.toSite.start
  have p1 := pa.setBP pb gb
  obtain ⟨t2,p2,bp2⟩ := Saving.pushSlot layout p1 (by decide)
    (p1.keep _ (by decide) (by decide)) 0x4732 2
    (push_r64_rex_effect_step_data 0x100004730 0x41 0x57 (by decide) (by decide))
    (push_r64_rex_effect_exact_data 0x100004730 0x41 0x57 (by decide) (by decide)) rfl rfl rfl
  obtain ⟨t3,p3,bp3⟩ := Saving.pushSlot layout p2 (by decide)
    (p2.keep _ (by decide) (by decide)) 0x4734 2
    (push_r64_rex_effect_step_data 0x100004732 0x41 0x56 (by decide) (by decide))
    (push_r64_rex_effect_exact_data 0x100004732 0x41 0x56 (by decide) (by decide)) rfl rfl rfl
  obtain ⟨t4,p4,bp4⟩ := Saving.pushSlot layout p3 (by decide)
    (p3.keep _ (by decide) (by decide)) 0x4736 2
    (push_r64_rex_effect_step_data 0x100004734 0x41 0x55 (by decide) (by decide))
    (push_r64_rex_effect_exact_data 0x100004734 0x41 0x55 (by decide) (by decide)) rfl rfl rfl
  obtain ⟨t5,p5,bp5⟩ := Saving.pushSlot layout p4 (by decide)
    (p4.keep _ (by decide) (by decide)) 0x4738 2
    (push_r64_rex_effect_step_data 0x100004736 0x41 0x54 (by decide) (by decide))
    (push_r64_rex_effect_exact_data 0x100004736 0x41 0x54 (by decide) (by decide)) rfl rfl rfl
  obtain ⟨t6,p6,bp6⟩ := Saving.pushSlot layout p5 (by decide)
    (p5.keep _ (by decide) (by decide)) 0x4739 1
    (push_r64_effect_step_data 0x100004738 0x53 (by decide))
    (push_r64_effect_exact_data 0x100004738 0x53 (by decide)) rfl rfl rfl
  refine ⟨t6,p6,?_⟩
  rw [bp6,bp5,bp4,bp3,bp2,gb]; exact pa.sp

theorem partsRestore [StackModel σ] (layout : ReturnLayout s after)
    (p6 : Exiting partsCode s t 0x48ab 6 after verdict) : ∃ u, Back s u after verdict := by
  obtain ⟨t5,p5⟩ := Exiting.popSlot layout p6 (by decide) 0x48ac 1
    (pop_r64_effect_step_data 0x1000048ab 0x5b (by decide) (by decide))
    (pop_r64_effect_exact_data 0x1000048ab 0x5b (by decide)) rfl rfl rfl
  obtain ⟨t4,p4⟩ := Exiting.popSlot layout p5 (by decide) 0x48ae 2
    (pop_r64_rex_effect_step_data 0x1000048ac 0x41 0x5c (by decide) (by decide) (by decide))
    (pop_r64_rex_effect_exact_data 0x1000048ac 0x41 0x5c (by decide) (by decide)) rfl rfl rfl
  obtain ⟨t3,p3⟩ := Exiting.popSlot layout p4 (by decide) 0x48b0 2
    (pop_r64_rex_effect_step_data 0x1000048ae 0x41 0x5d (by decide) (by decide) (by decide))
    (pop_r64_rex_effect_exact_data 0x1000048ae 0x41 0x5d (by decide) (by decide)) rfl rfl rfl
  obtain ⟨t2,p2⟩ := Exiting.popSlot layout p3 (by decide) 0x48b2 2
    (pop_r64_rex_effect_step_data 0x1000048b0 0x41 0x5e (by decide) (by decide) (by decide))
    (pop_r64_rex_effect_exact_data 0x1000048b0 0x41 0x5e (by decide) (by decide)) rfl rfl rfl
  obtain ⟨t1,p1⟩ := Exiting.popSlot layout p2 (by decide) 0x48b4 2
    (pop_r64_rex_effect_step_data 0x1000048b2 0x41 0x5f (by decide) (by decide) (by decide))
    (pop_r64_rex_effect_exact_data 0x1000048b2 0x41 0x5f (by decide) (by decide)) rfl rfl rfl
  obtain ⟨t0,p0⟩ := Exiting.popSlot layout p1 (by decide) 0x48b5 1
    (pop_r64_effect_step_data 0x1000048b4 0x5d (by decide) (by decide))
    (pop_r64_effect_exact_data 0x1000048b4 0x5d (by decide)) rfl rfl rfl
  exact Exiting.leave layout p0 rfl rfl

end JobChannel.HTTPS.Agent.ServiceElf.Decode
