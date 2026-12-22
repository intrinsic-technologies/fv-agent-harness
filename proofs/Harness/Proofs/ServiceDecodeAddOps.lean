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

def stageCode : Region := ⟨0x48b6, [
    0x55,0x48,0x89,0xe5,0x41,0x57,0x41,0x56,0x41,0x55,0x41,0x54,0x53,0x50,0x45,0x31,
    0xe4,0x83,0x3f,0x08,0x0f,0x84,0xaf,0x00,0x00,0x00,0x41,0x89,0xce,0x41,0x89,0xd7,
    0x48,0x89,0xfb,0x89,0x75,0xd4,0x89,0xc8,0x48,0x8d,0x04,0x80,0x48,0x8d,0x0d,0x67,
    0x2e,0x8a,0x00,0x8b,0x7c,0x81,0x0c,0x4c,0x8d,0x2d,0x7c,0x2e,0x9e,0x00,0x4c,0x01,
    0xef,0xe8,0xcc,0xb7,0xff,0xff,0x49,0x89,0xc1,0x45,0x31,0xe4,0xb8,0x00,0x00,0x00,
    0x00,0x45,0x85,0xff,0x74,0x23,0x44,0x89,0xf8,0x48,0x8d,0x04,0x80,0x48,0x8d,0x0d,
    0x36,0x2e,0x8a,0x00,0x8b,0x44,0x81,0x0c,0x49,0x01,0xc5,0x4c,0x89,0xef,0x4d,0x89,
    0xcd,0xe8,0x9c,0xb7,0xff,0xff,0x4d,0x89,0xe9,0x8d,0x48,0x01,0x45,0x85,0xff,0x41,
    0x0f,0x44,0xcf,0x44,0x01,0xc9,0x83,0xc1,0x05,0x8b,0x53,0x04,0xbe,0x00,0x00,0x10,
    0x00,0x29,0xd6,0x39,0xf1,0x44,0x8b,0x45,0xd4,0x77,0x2e,0x8b,0x33,0x8d,0x7e,0x01,
    0x89,0x3b,0x48,0x8d,0x34,0xb6,0x44,0x89,0x44,0xb3,0x08,0x44,0x89,0x7c,0xb3,0x0c,
    0x44,0x89,0x74,0xb3,0x10,0x89,0x44,0xb3,0x14,0x44,0x89,0x4c,0xb3,0x18,0x01,0xd1,
    0x89,0x4b,0x04,0x41,0xbc,0x01,0x00,0x00,0x00,0x44,0x89,0xe0,0x48,0x83,0xc4,0x08,
    0x5b,0x41,0x5c,0x41,0x5d,0x41,0x5e,0x41,0x5f,0x5d,0xc3]⟩

theorem stageFound : stageCode.found image := sectionAt (by decide +kernel)

variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u origin : X86.State σ}

theorem x48b7 (h : Cursor stageCode origin s 0x48b7) :
    ∃ t, Cursor stageCode origin t 0x48ba ∧
      gpr t = setReg (gpr s) 5 (gpr s 4) := by
  obtain ⟨t,go,e⟩ := exec h 0x48ba
    (mov_r64_r64_effect_step 0x1000048b7 0x48 0xe5 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x1000048b7 0x48 0xe5 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 5) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 5,.rip]; simp; exact ne) rfl

theorem x48c3 [DataModel σ] [StackModel σ] (h : Binary.Site stageCode s 0x48c3)
    (w : DataWritable s (pushAddr s) 8) : ∃ t, Pushed s t 0x48c4 (gpr s 0) :=
  h.pushReg w 0x48c4 0 1
    (push_r64_effect_step_data 0x1000048c3 0x50 (by decide))
    (push_r64_effect_exact_data 0x1000048c3 0x50 (by decide)) rfl rfl rfl

theorem x48c4 (h : Cursor stageCode origin s 0x48c4) :
    ∃ t, Cursor stageCode origin t 0x48c7 ∧
      gpr t = setReg (gpr s) 12 ((dword s 12 ^^^ dword s 12).setWidth 64) := by
  obtain ⟨t,go,e⟩ := exec h 0x48c7
    (xor_r32_r32_rex_effect_step 0x1000048c4 0x45 0xe4 (by decide) (by decide))
    (xor_r32_r32_rex_effect_exact 0x1000048c4 0x45 0xe4 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 12) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 12,.flags,.rip]; simp; exact ne) rfl

theorem x48c7 [DataModel σ] (h : Cursor stageCode origin s 0x48c7) (rd : DataReadable s (gpr s 7 + 0) 4) :
    ∃ t, Cursor stageCode origin t 0x48ca ∧
      gpr t = gpr s ∧
      cond t 4 = (memLoad s.external (gpr s 7 + 0) 32 == (0x8 : BitVec 32)) := by
  obtain ⟨t,go,e⟩ := exec h 0x48ca
    (cmp_m32_imm8_effect_step_data 0x1000048c7 (.base 7 .none) (by decide) (by decide) (by decide) 0x8)
    (cmp_m32_imm8_effect_exact_data 0x1000048c7 (.base 7 .none) (by decide) (by decide) (by decide) 0x8)
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (memLoad s.external (gpr s 7 + 0) 32) ((0x8 : BitVec 32)) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF]

theorem x48ca [DataModel σ] (h : Cursor stageCode origin s 0x48ca) :
    ∃ t, Cursor stageCode origin t (if cond s 4 then 0x497f else 0x48d0) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := exec h (if cond s 4 then 0x497f else 0x48d0)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000048ca)
      (jcc_rel32_effect_step 0x1000048ca 4 0xaf) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000048ca)
      (jcc_rel32_effect_exact 0x1000048ca 4 0xaf) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x497f else pcAt 0x48d0) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x48d0 (h : Cursor stageCode origin s 0x48d0) :
    ∃ t, Cursor stageCode origin t 0x48d3 ∧
      gpr t = setReg (gpr s) 14 ((dword s 1).setWidth 64) := by
  obtain ⟨t,go,e⟩ := exec h 0x48d3
    (mov_r32_r32_rex_effect_step 0x1000048d0 0x41 0xce (by decide) (by decide))
    (mov_r32_r32_rex_effect_exact 0x1000048d0 0x41 0xce (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 14) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 14,.rip]; simp; exact ne) rfl

theorem x48d3 (h : Cursor stageCode origin s 0x48d3) :
    ∃ t, Cursor stageCode origin t 0x48d6 ∧
      gpr t = setReg (gpr s) 15 ((dword s 2).setWidth 64) := by
  obtain ⟨t,go,e⟩ := exec h 0x48d6
    (mov_r32_r32_rex_effect_step 0x1000048d3 0x41 0xd7 (by decide) (by decide))
    (mov_r32_r32_rex_effect_exact 0x1000048d3 0x41 0xd7 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 15) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 15,.rip]; simp; exact ne) rfl

theorem x48d6 (h : Cursor stageCode origin s 0x48d6) :
    ∃ t, Cursor stageCode origin t 0x48d9 ∧
      gpr t = setReg (gpr s) 3 (gpr s 7) := by
  obtain ⟨t,go,e⟩ := exec h 0x48d9
    (mov_r64_r64_effect_step 0x1000048d6 0x48 0xfb (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x1000048d6 0x48 0xfb (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 3) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 3,.rip]; simp; exact ne) rfl

theorem x48d9 [DataModel σ] (h : Binary.Site stageCode s 0x48d9)
    (w : DataWritable s (gpr s 5 + (-44#64)) 4) :
    ∃ t, PutBlock s t 0x48dc (gpr s 5 + (-44#64)) (dword s 6) := by
  refine putBlock (n := 32) h 0x48dc w (dword s 6)
    (mov_m32_r32_low_effect_step_data 0x1000048d9 6 (.base 5 (.d8 0xd4)) (by decide) (by decide) (by decide))
    (mov_m32_r32_low_effect_exact_data 0x1000048d9 6 (.base 5 (.d8 0xd4)) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM32R32LowEffect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM32R32LowEffect]) rfl)

theorem x48dc (h : Cursor stageCode origin s 0x48dc) :
    ∃ t, Cursor stageCode origin t 0x48de ∧
      gpr t = setReg (gpr s) 0 ((dword s 1).setWidth 64) := by
  obtain ⟨t,go,e⟩ := exec h 0x48de
    (mov_r32_r32_effect_step 0x1000048dc 0xc8 (by decide))
    (mov_r32_r32_effect_exact 0x1000048dc 0xc8 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem x48de (h : Cursor stageCode origin s 0x48de) :
    ∃ t, Cursor stageCode origin t 0x48e2 ∧
      gpr t = setReg (gpr s) 0 ((gpr s 0 + (gpr s 0 <<< (2 : Nat)) + 0)) := by
  obtain ⟨t,go,e⟩ := exec h 0x48e2
    (lea_r64_effect_step 0x1000048de 0x48 (by decide) 0 (.sib 0 (some 0) 2 .none) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x1000048de 0x48 (by decide) 0 (.sib 0 (some 0) 2 .none) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem x48e2 (h : Cursor stageCode origin s 0x48e2) :
    ∃ t, Cursor stageCode origin t 0x48e9 ∧
      gpr t = setReg (gpr s) 1 (0x1008a7750) := by
  obtain ⟨t,go,e⟩ := exec h 0x48e9
    (lea_r64_effect_step 0x1000048e2 0x48 (by decide) 1 (.rip 0x8a2e67) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x1000048e2 0x48 (by decide) 1 (.rip 0x8a2e67) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem x48e9 [DataModel σ] (h : Cursor stageCode origin s 0x48e9) (rd : DataReadable s (gpr s 1 + (gpr s 0 <<< (2 : Nat)) + 0xc) 4) :
    ∃ t, Cursor stageCode origin t 0x48ed ∧
      gpr t = setReg (gpr s) 7 ((memLoad s.external (gpr s 1 + (gpr s 0 <<< (2 : Nat)) + 0xc) 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := exec h 0x48ed
    (mov_r32_m32_low_effect_step_data 0x1000048e9 7 (.sib 1 (some 0) 2 (.d8 0xc)) (by decide) (by decide) (by decide))
    (mov_r32_m32_low_effect_exact_data 0x1000048e9 7 (.sib 1 (some 0) 2 (.d8 0xc)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem x48ed (h : Cursor stageCode origin s 0x48ed) :
    ∃ t, Cursor stageCode origin t 0x48f4 ∧
      gpr t = setReg (gpr s) 13 (0x1009e7770) := by
  obtain ⟨t,go,e⟩ := exec h 0x48f4
    (lea_r64_effect_step 0x1000048ed 0x4c (by decide) 5 (.rip 0x9e2e7c) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x1000048ed 0x4c (by decide) 5 (.rip 0x9e2e7c) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 13) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 13,.rip]; simp; exact ne) rfl

theorem x48f4 (h : Cursor stageCode origin s 0x48f4) :
    ∃ t, Cursor stageCode origin t 0x48f7 ∧
      gpr t = setReg (gpr s) 7 (gpr s 7 + gpr s 13) := by
  obtain ⟨t,go,e⟩ := exec h 0x48f7
    (add_r64_r64_effect_step 0x1000048f4 0x4c 0xef (by decide) (by decide))
    (add_r64_r64_effect_exact 0x1000048f4 0x4c 0xef (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.flags,.rip]; simp; exact ne) rfl

theorem x48f7 [DataModel σ] [StackModel σ] (h : Binary.Site stageCode s 0x48f7)
    (w : DataWritable s (pushAddr s) 8) : ∃ t, Pushed s t 0xc8 (pcAt 0x48fc) :=
  h.direct w 0xc8 0x48fc 0xffffb7cc rfl rfl rfl rfl (by decide)

theorem x48fc (h : Cursor stageCode origin s 0x48fc) :
    ∃ t, Cursor stageCode origin t 0x48ff ∧
      gpr t = setReg (gpr s) 9 (gpr s 0) := by
  obtain ⟨t,go,e⟩ := exec h 0x48ff
    (mov_r64_r64_effect_step 0x1000048fc 0x49 0xc1 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x1000048fc 0x49 0xc1 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 9) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 9,.rip]; simp; exact ne) rfl

theorem x48ff (h : Cursor stageCode origin s 0x48ff) :
    ∃ t, Cursor stageCode origin t 0x4902 ∧
      gpr t = setReg (gpr s) 12 ((dword s 12 ^^^ dword s 12).setWidth 64) := by
  obtain ⟨t,go,e⟩ := exec h 0x4902
    (xor_r32_r32_rex_effect_step 0x1000048ff 0x45 0xe4 (by decide) (by decide))
    (xor_r32_r32_rex_effect_exact 0x1000048ff 0x45 0xe4 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 12) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 12,.flags,.rip]; simp; exact ne) rfl

theorem x4902 (h : Cursor stageCode origin s 0x4902) :
    ∃ t, Cursor stageCode origin t 0x4907 ∧
      gpr t = setReg (gpr s) 0 ((0x0 : BitVec 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := exec h 0x4907
    (mov_r32_imm32_effect_step 0x100004902 0xb8 (by decide) 0x0)
    (mov_r32_imm32_effect_exact 0x100004902 0xb8 (by decide) 0x0)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem x4907 (h : Cursor stageCode origin s 0x4907) :
    ∃ t, Cursor stageCode origin t 0x490a ∧
      gpr t = gpr s ∧
      cond t 4 = (dword s 15 == 0) := by
  obtain ⟨t,go,e⟩ := exec h 0x490a
    (test_r32_r32_rex_effect_step 0x100004907 0x45 0xff (by decide) (by decide))
    (test_r32_r32_rex_effect_exact 0x100004907 0x45 0xff (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((dword s 15 &&& dword s 15) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,f,BitVec.and_self]

theorem x490a [DataModel σ] (h : Cursor stageCode origin s 0x490a) :
    ∃ t, Cursor stageCode origin t (if cond s 4 then 0x492f else 0x490c) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := exec h (if cond s 4 then 0x492f else 0x490c)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000490a)
      (jcc_rel8_effect_step 0x10000490a 4 0x23) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000490a)
      (jcc_rel8_effect_exact 0x10000490a 4 0x23) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x492f else pcAt 0x490c) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x490c (h : Cursor stageCode origin s 0x490c) :
    ∃ t, Cursor stageCode origin t 0x490f ∧
      gpr t = setReg (gpr s) 0 ((dword s 15).setWidth 64) := by
  obtain ⟨t,go,e⟩ := exec h 0x490f
    (mov_r32_r32_rex_effect_step 0x10000490c 0x44 0xf8 (by decide) (by decide))
    (mov_r32_r32_rex_effect_exact 0x10000490c 0x44 0xf8 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem x490f (h : Cursor stageCode origin s 0x490f) :
    ∃ t, Cursor stageCode origin t 0x4913 ∧
      gpr t = setReg (gpr s) 0 ((gpr s 0 + (gpr s 0 <<< (2 : Nat)) + 0)) := by
  obtain ⟨t,go,e⟩ := exec h 0x4913
    (lea_r64_effect_step 0x10000490f 0x48 (by decide) 0 (.sib 0 (some 0) 2 .none) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x10000490f 0x48 (by decide) 0 (.sib 0 (some 0) 2 .none) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem x4913 (h : Cursor stageCode origin s 0x4913) :
    ∃ t, Cursor stageCode origin t 0x491a ∧
      gpr t = setReg (gpr s) 1 (0x1008a7750) := by
  obtain ⟨t,go,e⟩ := exec h 0x491a
    (lea_r64_effect_step 0x100004913 0x48 (by decide) 1 (.rip 0x8a2e36) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100004913 0x48 (by decide) 1 (.rip 0x8a2e36) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem x491a [DataModel σ] (h : Cursor stageCode origin s 0x491a) (rd : DataReadable s (gpr s 1 + (gpr s 0 <<< (2 : Nat)) + 0xc) 4) :
    ∃ t, Cursor stageCode origin t 0x491e ∧
      gpr t = setReg (gpr s) 0 ((memLoad s.external (gpr s 1 + (gpr s 0 <<< (2 : Nat)) + 0xc) 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := exec h 0x491e
    (mov_r32_m32_low_effect_step_data 0x10000491a 0 (.sib 1 (some 0) 2 (.d8 0xc)) (by decide) (by decide) (by decide))
    (mov_r32_m32_low_effect_exact_data 0x10000491a 0 (.sib 1 (some 0) 2 (.d8 0xc)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem x491e (h : Cursor stageCode origin s 0x491e) :
    ∃ t, Cursor stageCode origin t 0x4921 ∧
      gpr t = setReg (gpr s) 13 (gpr s 13 + gpr s 0) := by
  obtain ⟨t,go,e⟩ := exec h 0x4921
    (add_r64_r64_effect_step 0x10000491e 0x49 0xc5 (by decide) (by decide))
    (add_r64_r64_effect_exact 0x10000491e 0x49 0xc5 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 13) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 13,.flags,.rip]; simp; exact ne) rfl

theorem x4921 (h : Cursor stageCode origin s 0x4921) :
    ∃ t, Cursor stageCode origin t 0x4924 ∧
      gpr t = setReg (gpr s) 7 (gpr s 13) := by
  obtain ⟨t,go,e⟩ := exec h 0x4924
    (mov_r64_r64_effect_step 0x100004921 0x4c 0xef (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100004921 0x4c 0xef (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem x4924 (h : Cursor stageCode origin s 0x4924) :
    ∃ t, Cursor stageCode origin t 0x4927 ∧
      gpr t = setReg (gpr s) 13 (gpr s 9) := by
  obtain ⟨t,go,e⟩ := exec h 0x4927
    (mov_r64_r64_effect_step 0x100004924 0x4d 0xcd (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100004924 0x4d 0xcd (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 13) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 13,.rip]; simp; exact ne) rfl

theorem x4927 [DataModel σ] [StackModel σ] (h : Binary.Site stageCode s 0x4927)
    (w : DataWritable s (pushAddr s) 8) : ∃ t, Pushed s t 0xc8 (pcAt 0x492c) :=
  h.direct w 0xc8 0x492c 0xffffb79c rfl rfl rfl rfl (by decide)

theorem x492c (h : Cursor stageCode origin s 0x492c) :
    ∃ t, Cursor stageCode origin t 0x492f ∧
      gpr t = setReg (gpr s) 9 (gpr s 13) := by
  obtain ⟨t,go,e⟩ := exec h 0x492f
    (mov_r64_r64_effect_step 0x10000492c 0x4d 0xe9 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x10000492c 0x4d 0xe9 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 9) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 9,.rip]; simp; exact ne) rfl

theorem x492f (h : Cursor stageCode origin s 0x492f) :
    ∃ t, Cursor stageCode origin t 0x4932 ∧
      gpr t = setReg (gpr s) 1 (((gpr s 0 + 0x1).setWidth 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := exec h 0x4932
    (lea_r32_effect_step 0x10000492f 1 (.base 0 (.d8 0x1)) (by decide) (by decide) (by decide))
    (lea_r32_effect_exact 0x10000492f 1 (.base 0 (.d8 0x1)) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem x4932 (h : Cursor stageCode origin s 0x4932) :
    ∃ t, Cursor stageCode origin t 0x4935 ∧
      gpr t = gpr s ∧
      cond t 4 = (dword s 15 == 0) := by
  obtain ⟨t,go,e⟩ := exec h 0x4935
    (test_r32_r32_rex_effect_step 0x100004932 0x45 0xff (by decide) (by decide))
    (test_r32_r32_rex_effect_exact 0x100004932 0x45 0xff (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((dword s 15 &&& dword s 15) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,f,BitVec.and_self]

theorem x4935 (h : Cursor stageCode origin s 0x4935) :
    ∃ t, Cursor stageCode origin t 0x4939 ∧
      gpr t = setReg (gpr s) 1 ((if cond s 4 then dword s 15 else dword s 1).setWidth 64) := by
  obtain ⟨t,go,e⟩ := exec h 0x4939
    (X86Proofs.Lift.StepEffect.atFlags fun c => (cmov_r32_r32_rex_effect_step 0x100004935 4 0x41 (by decide) 0xcf (by decide) c))
    (X86Proofs.Lift.StepExact.atFlags fun c => (cmov_r32_r32_rex_effect_exact 0x100004935 4 0x41 (by decide) 0xcf (by decide) c))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem x4939 (h : Cursor stageCode origin s 0x4939) :
    ∃ t, Cursor stageCode origin t 0x493c ∧
      gpr t = setReg (gpr s) 1 ((dword s 1 + dword s 9).setWidth 64) := by
  obtain ⟨t,go,e⟩ := exec h 0x493c
    (add_r32_r32_rex_effect_step 0x100004939 0x44 0xc9 (by decide) (by decide))
    (add_r32_r32_rex_effect_exact 0x100004939 0x44 0xc9 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl

theorem x493c (h : Cursor stageCode origin s 0x493c) :
    ∃ t, Cursor stageCode origin t 0x493f ∧
      gpr t = setReg (gpr s) 1 ((dword s 1 + 0x5).setWidth 64) := by
  obtain ⟨t,go,e⟩ := exec h 0x493f
    (add_r32_imm8_effect_step 0x10000493c 0xc1 0x5 (by decide) (by decide))
    (add_r32_imm8_effect_exact 0x10000493c 0xc1 0x5 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl

theorem x493f [DataModel σ] (h : Cursor stageCode origin s 0x493f) (rd : DataReadable s (gpr s 3 + 0x4) 4) :
    ∃ t, Cursor stageCode origin t 0x4942 ∧
      gpr t = setReg (gpr s) 2 ((memLoad s.external (gpr s 3 + 0x4) 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := exec h 0x4942
    (mov_r32_m32_low_effect_step_data 0x10000493f 2 (.base 3 (.d8 0x4)) (by decide) (by decide) (by decide))
    (mov_r32_m32_low_effect_exact_data 0x10000493f 2 (.base 3 (.d8 0x4)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem x4942 (h : Cursor stageCode origin s 0x4942) :
    ∃ t, Cursor stageCode origin t 0x4947 ∧
      gpr t = setReg (gpr s) 6 ((0x100000 : BitVec 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := exec h 0x4947
    (mov_r32_imm32_effect_step 0x100004942 0xbe (by decide) 0x100000)
    (mov_r32_imm32_effect_exact 0x100004942 0xbe (by decide) 0x100000)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem x4947 (h : Cursor stageCode origin s 0x4947) :
    ∃ t, Cursor stageCode origin t 0x4949 ∧
      gpr t = setReg (gpr s) 6 ((dword s 6 - dword s 2).setWidth 64) := by
  obtain ⟨t,go,e⟩ := exec h 0x4949
    (sub_r32_r32_effect_step 0x100004947 0xd6 (by decide))
    (sub_r32_r32_effect_exact 0x100004947 0xd6 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.flags,.rip]; simp; exact ne) rfl

theorem x4949 (h : Cursor stageCode origin s 0x4949) :
    ∃ t, Cursor stageCode origin t 0x494b ∧
      gpr t = gpr s ∧
      cond t 7 = !decide ((dword s 1).toNat ≤ (dword s 6).toNat) := by
  obtain ⟨t,go,e⟩ := exec h 0x494b
    (cmp_r32_r32_effect_step 0x100004949 0xf1 (by decide))
    (cmp_r32_r32_effect_exact 0x100004949 0xf1 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 1) (dword s 6) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_7,f,Refine.cmpSpec_CF,cmpSpec_ZF,Refine.toNat_lt_or_beq]

theorem x494b [DataModel σ] (h : Cursor stageCode origin s 0x494b) (rd : DataReadable s (gpr s 5 + (-44#64)) 4) :
    ∃ t, Cursor stageCode origin t 0x494f ∧
      gpr t = setReg (gpr s) 8 ((memLoad s.external (gpr s 5 + (-44#64)) 32).setWidth 64) ∧ cond t 7 = cond s 7 := by
  obtain ⟨t,go,e⟩ := exec h 0x494f
    (mov_r32_m32_effect_step_data 0x10000494b 0x44 (by decide) 0 (.base 5 (.d8 0xd4)) (by decide) (by decide) (by decide))
    (mov_r32_m32_effect_exact_data 0x10000494b 0x44 (by decide) 0 (.base 5 (.d8 0xd4)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · refine written (t := t) (s := s) (d := 8) e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 8,.rip]; simp; exact ne) rfl
  · have f : CoreTransfer.status t = CoreTransfer.status s :=
      e.agrees.agree .flags (by change _ ∉ [Component.reg 8,.rip]; decide) rfl
    rw [CoreTransfer.cond,CoreTransfer.cond,f]

theorem x494f [DataModel σ] (h : Cursor stageCode origin s 0x494f) :
    ∃ t, Cursor stageCode origin t (if cond s 7 then 0x497f else 0x4951) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := exec h (if cond s 7 then 0x497f else 0x4951)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000494f)
      (jcc_rel8_effect_step 0x10000494f 7 0x2e) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000494f)
      (jcc_rel8_effect_exact 0x10000494f 7 0x2e) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 7 then pcAt 0x497f else pcAt 0x4951) = _; cases cond s 7 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x4951 [DataModel σ] (h : Cursor stageCode origin s 0x4951) (rd : DataReadable s (gpr s 3 + 0) 4) :
    ∃ t, Cursor stageCode origin t 0x4953 ∧
      gpr t = setReg (gpr s) 6 ((memLoad s.external (gpr s 3 + 0) 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := exec h 0x4953
    (mov_r32_m32_low_effect_step_data 0x100004951 6 (.base 3 .none) (by decide) (by decide) (by decide))
    (mov_r32_m32_low_effect_exact_data 0x100004951 6 (.base 3 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem x4953 (h : Cursor stageCode origin s 0x4953) :
    ∃ t, Cursor stageCode origin t 0x4956 ∧
      gpr t = setReg (gpr s) 7 (((gpr s 6 + 0x1).setWidth 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := exec h 0x4956
    (lea_r32_effect_step 0x100004953 7 (.base 6 (.d8 0x1)) (by decide) (by decide) (by decide))
    (lea_r32_effect_exact 0x100004953 7 (.base 6 (.d8 0x1)) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem x4956 [DataModel σ] (h : Binary.Site stageCode s 0x4956)
    (w : DataWritable s (gpr s 3 + 0) 4) :
    ∃ t, PutBlock s t 0x4958 (gpr s 3 + 0) (dword s 7) := by
  refine putBlock (n := 32) h 0x4958 w (dword s 7)
    (mov_m32_r32_low_effect_step_data 0x100004956 7 (.base 3 .none) (by decide) (by decide) (by decide))
    (mov_m32_r32_low_effect_exact_data 0x100004956 7 (.base 3 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM32R32LowEffect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM32R32LowEffect]) rfl)

theorem x4958 (h : Cursor stageCode origin s 0x4958) :
    ∃ t, Cursor stageCode origin t 0x495c ∧
      gpr t = setReg (gpr s) 6 ((gpr s 6 + (gpr s 6 <<< (2 : Nat)) + 0)) := by
  obtain ⟨t,go,e⟩ := exec h 0x495c
    (lea_r64_effect_step 0x100004958 0x48 (by decide) 6 (.sib 6 (some 6) 2 .none) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100004958 0x48 (by decide) 6 (.sib 6 (some 6) 2 .none) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem x495c [DataModel σ] (h : Binary.Site stageCode s 0x495c)
    (w : DataWritable s (gpr s 3 + (gpr s 6 <<< (2 : Nat)) + 0x8) 4) :
    ∃ t, PutBlock s t 0x4961 (gpr s 3 + (gpr s 6 <<< (2 : Nat)) + 0x8) (dword s 8) := by
  refine putBlock (n := 32) h 0x4961 w (dword s 8)
    (mov_m32_r32_effect_step_data 0x10000495c 0x44 (by decide) 0 (.sib 3 (some 6) 2 (.d8 0x8)) (by decide) (by decide) (by decide))
    (mov_m32_r32_effect_exact_data 0x10000495c 0x44 (by decide) 0 (.sib 3 (some 6) 2 (.d8 0x8)) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM32R32Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM32R32Effect]) rfl)

theorem x4961 [DataModel σ] (h : Binary.Site stageCode s 0x4961)
    (w : DataWritable s (gpr s 3 + (gpr s 6 <<< (2 : Nat)) + 0xc) 4) :
    ∃ t, PutBlock s t 0x4966 (gpr s 3 + (gpr s 6 <<< (2 : Nat)) + 0xc) (dword s 15) := by
  refine putBlock (n := 32) h 0x4966 w (dword s 15)
    (mov_m32_r32_effect_step_data 0x100004961 0x44 (by decide) 7 (.sib 3 (some 6) 2 (.d8 0xc)) (by decide) (by decide) (by decide))
    (mov_m32_r32_effect_exact_data 0x100004961 0x44 (by decide) 7 (.sib 3 (some 6) 2 (.d8 0xc)) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM32R32Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM32R32Effect]) rfl)

theorem x4966 [DataModel σ] (h : Binary.Site stageCode s 0x4966)
    (w : DataWritable s (gpr s 3 + (gpr s 6 <<< (2 : Nat)) + 0x10) 4) :
    ∃ t, PutBlock s t 0x496b (gpr s 3 + (gpr s 6 <<< (2 : Nat)) + 0x10) (dword s 14) := by
  refine putBlock (n := 32) h 0x496b w (dword s 14)
    (mov_m32_r32_effect_step_data 0x100004966 0x44 (by decide) 6 (.sib 3 (some 6) 2 (.d8 0x10)) (by decide) (by decide) (by decide))
    (mov_m32_r32_effect_exact_data 0x100004966 0x44 (by decide) 6 (.sib 3 (some 6) 2 (.d8 0x10)) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM32R32Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM32R32Effect]) rfl)

theorem x496b [DataModel σ] (h : Binary.Site stageCode s 0x496b)
    (w : DataWritable s (gpr s 3 + (gpr s 6 <<< (2 : Nat)) + 0x14) 4) :
    ∃ t, PutBlock s t 0x496f (gpr s 3 + (gpr s 6 <<< (2 : Nat)) + 0x14) (dword s 0) := by
  refine putBlock (n := 32) h 0x496f w (dword s 0)
    (mov_m32_r32_low_effect_step_data 0x10000496b 0 (.sib 3 (some 6) 2 (.d8 0x14)) (by decide) (by decide) (by decide))
    (mov_m32_r32_low_effect_exact_data 0x10000496b 0 (.sib 3 (some 6) 2 (.d8 0x14)) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM32R32LowEffect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM32R32LowEffect]) rfl)

theorem x496f [DataModel σ] (h : Binary.Site stageCode s 0x496f)
    (w : DataWritable s (gpr s 3 + (gpr s 6 <<< (2 : Nat)) + 0x18) 4) :
    ∃ t, PutBlock s t 0x4974 (gpr s 3 + (gpr s 6 <<< (2 : Nat)) + 0x18) (dword s 9) := by
  refine putBlock (n := 32) h 0x4974 w (dword s 9)
    (mov_m32_r32_effect_step_data 0x10000496f 0x44 (by decide) 1 (.sib 3 (some 6) 2 (.d8 0x18)) (by decide) (by decide) (by decide))
    (mov_m32_r32_effect_exact_data 0x10000496f 0x44 (by decide) 1 (.sib 3 (some 6) 2 (.d8 0x18)) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM32R32Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM32R32Effect]) rfl)

theorem x4974 (h : Cursor stageCode origin s 0x4974) :
    ∃ t, Cursor stageCode origin t 0x4976 ∧
      gpr t = setReg (gpr s) 1 ((dword s 1 + dword s 2).setWidth 64) := by
  obtain ⟨t,go,e⟩ := exec h 0x4976
    (add_r32_r32_effect_step 0x100004974 0xd1 (by decide))
    (add_r32_r32_effect_exact 0x100004974 0xd1 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl

theorem x4976 [DataModel σ] (h : Binary.Site stageCode s 0x4976)
    (w : DataWritable s (gpr s 3 + 0x4) 4) :
    ∃ t, PutBlock s t 0x4979 (gpr s 3 + 0x4) (dword s 1) := by
  refine putBlock (n := 32) h 0x4979 w (dword s 1)
    (mov_m32_r32_low_effect_step_data 0x100004976 1 (.base 3 (.d8 0x4)) (by decide) (by decide) (by decide))
    (mov_m32_r32_low_effect_exact_data 0x100004976 1 (.base 3 (.d8 0x4)) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM32R32LowEffect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM32R32LowEffect]) rfl)

theorem x4979 (h : Cursor stageCode origin s 0x4979) :
    ∃ t, Cursor stageCode origin t 0x497f ∧
      gpr t = setReg (gpr s) 12 ((0x1 : BitVec 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := exec h 0x497f
    (mov_r32_imm32_rex_effect_step 0x100004979 0x41 0xbc (by decide) (by decide) 0x1)
    (mov_r32_imm32_rex_effect_exact 0x100004979 0x41 0xbc (by decide) (by decide) 0x1)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 12) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 12,.rip]; simp; exact ne) rfl

theorem x497f (h : Cursor stageCode origin s 0x497f) :
    ∃ t, Cursor stageCode origin t 0x4982 ∧
      gpr t = setReg (gpr s) 0 ((dword s 12).setWidth 64) := by
  obtain ⟨t,go,e⟩ := exec h 0x4982
    (mov_r32_r32_rex_effect_step 0x10000497f 0x44 0xe0 (by decide) (by decide))
    (mov_r32_r32_rex_effect_exact 0x10000497f 0x44 0xe0 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem x4982 (h : Cursor stageCode origin s 0x4982) :
    ∃ t, Cursor stageCode origin t 0x4986 ∧
      gpr t = setReg (gpr s) 4 (gpr s 4 + 0x8) := by
  obtain ⟨t,go,e⟩ := exec h 0x4986
    (add_r64_imm8_effect_step 0x100004982 0x48 0xc4 0x8 (by decide) (by decide) (by decide))
    (add_r64_imm8_effect_exact 0x100004982 0x48 0xc4 0x8 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 4) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 4,.flags,.rip]; simp; exact ne) rfl

open ToolsArgs (ReturnLayout SavedLayout Saving slotSP savedIndex)
variable {after : σ} {verdict : Word} [DataModel σ]

theorem stageSave [StackModel σ] (layout : SavedLayout stageCode s) (start : Binary.Site stageCode s 0x48b6) :
    ∃ t, Saving stageCode s t 0x48c3 6 ∧ gpr t 5 = slotSP s 1 := by
  have p : Saving stageCode s s 0x48b6 0 := ⟨start,.nil _,rfl,rfl,fun _ _ _ => rfl⟩
  obtain ⟨a,pa,_⟩ := Saving.pushSlot layout p (by decide) rfl 0x48b7 1
    (push_r64_effect_step_data 0x1000048b6 0x55 (by decide))
    (push_r64_effect_exact_data 0x1000048b6 0x55 (by decide)) rfl rfl rfl
  obtain ⟨b,pb,gb⟩ := x48b7 pa.toSite.start
  have p1 := pa.setBP pb gb
  obtain ⟨t2,p2,bp2⟩ := Saving.pushSlot layout p1 (by decide)
    (p1.keep _ (by decide) (by decide)) 0x48bc 2
    (push_r64_rex_effect_step_data 0x1000048ba 0x41 0x57 (by decide) (by decide))
    (push_r64_rex_effect_exact_data 0x1000048ba 0x41 0x57 (by decide) (by decide)) rfl rfl rfl
  obtain ⟨t3,p3,bp3⟩ := Saving.pushSlot layout p2 (by decide)
    (p2.keep _ (by decide) (by decide)) 0x48be 2
    (push_r64_rex_effect_step_data 0x1000048bc 0x41 0x56 (by decide) (by decide))
    (push_r64_rex_effect_exact_data 0x1000048bc 0x41 0x56 (by decide) (by decide)) rfl rfl rfl
  obtain ⟨t4,p4,bp4⟩ := Saving.pushSlot layout p3 (by decide)
    (p3.keep _ (by decide) (by decide)) 0x48c0 2
    (push_r64_rex_effect_step_data 0x1000048be 0x41 0x55 (by decide) (by decide))
    (push_r64_rex_effect_exact_data 0x1000048be 0x41 0x55 (by decide) (by decide)) rfl rfl rfl
  obtain ⟨t5,p5,bp5⟩ := Saving.pushSlot layout p4 (by decide)
    (p4.keep _ (by decide) (by decide)) 0x48c2 2
    (push_r64_rex_effect_step_data 0x1000048c0 0x41 0x54 (by decide) (by decide))
    (push_r64_rex_effect_exact_data 0x1000048c0 0x41 0x54 (by decide) (by decide)) rfl rfl rfl
  obtain ⟨t6,p6,bp6⟩ := Saving.pushSlot layout p5 (by decide)
    (p5.keep _ (by decide) (by decide)) 0x48c3 1
    (push_r64_effect_step_data 0x1000048c2 0x53 (by decide))
    (push_r64_effect_exact_data 0x1000048c2 0x53 (by decide)) rfl rfl rfl
  refine ⟨t6,p6,?_⟩
  rw [bp6,bp5,bp4,bp3,bp2,gb]; exact pa.sp

theorem stageRestore [StackModel σ] (layout : ReturnLayout s after)
    (p6 : Exiting stageCode s t 0x4986 6 after verdict) : ∃ u, Back s u after verdict := by
  obtain ⟨t5,p5⟩ := Exiting.popSlot layout p6 (by decide) 0x4987 1
    (pop_r64_effect_step_data 0x100004986 0x5b (by decide) (by decide))
    (pop_r64_effect_exact_data 0x100004986 0x5b (by decide)) rfl rfl rfl
  obtain ⟨t4,p4⟩ := Exiting.popSlot layout p5 (by decide) 0x4989 2
    (pop_r64_rex_effect_step_data 0x100004987 0x41 0x5c (by decide) (by decide) (by decide))
    (pop_r64_rex_effect_exact_data 0x100004987 0x41 0x5c (by decide) (by decide)) rfl rfl rfl
  obtain ⟨t3,p3⟩ := Exiting.popSlot layout p4 (by decide) 0x498b 2
    (pop_r64_rex_effect_step_data 0x100004989 0x41 0x5d (by decide) (by decide) (by decide))
    (pop_r64_rex_effect_exact_data 0x100004989 0x41 0x5d (by decide) (by decide)) rfl rfl rfl
  obtain ⟨t2,p2⟩ := Exiting.popSlot layout p3 (by decide) 0x498d 2
    (pop_r64_rex_effect_step_data 0x10000498b 0x41 0x5e (by decide) (by decide) (by decide))
    (pop_r64_rex_effect_exact_data 0x10000498b 0x41 0x5e (by decide) (by decide)) rfl rfl rfl
  obtain ⟨t1,p1⟩ := Exiting.popSlot layout p2 (by decide) 0x498f 2
    (pop_r64_rex_effect_step_data 0x10000498d 0x41 0x5f (by decide) (by decide) (by decide))
    (pop_r64_rex_effect_exact_data 0x10000498d 0x41 0x5f (by decide) (by decide)) rfl rfl rfl
  obtain ⟨t0,p0⟩ := Exiting.popSlot layout p1 (by decide) 0x4990 1
    (pop_r64_effect_step_data 0x10000498f 0x5d (by decide) (by decide))
    (pop_r64_effect_exact_data 0x10000498f 0x5d (by decide)) rfl rfl rfl
  exact Exiting.leave layout p0 rfl rfl

end JobChannel.HTTPS.Agent.ServiceElf.Decode
