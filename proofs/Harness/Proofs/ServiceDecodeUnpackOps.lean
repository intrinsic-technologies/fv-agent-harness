import X86Proofs.Instructions.Bts.Generated.RR.Triple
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

def unpackCode : Region := ⟨0x43fb, [
    0x55,0x48,0x89,0xe5,0x41,0x57,0x41,0x56,0x41,0x55,0x41,0x54,0x53,0x48,0x83,0xec,
    0x28,0x48,0x89,0x7d,0xc8,0x89,0xf8,0x48,0x8d,0x1c,0x80,0x48,0x8d,0x05,0x33,0x33,
    0x8a,0x00,0x45,0x31,0xe4,0x83,0x3c,0x98,0x01,0x0f,0x85,0xaa,0x01,0x00,0x00,0x49,
    0x89,0xf5,0x45,0x31,0xe4,0xba,0x50,0x00,0x00,0x00,0x48,0x89,0xf7,0x31,0xf6,0xe8,
    0x43,0xbc,0xff,0xff,0x48,0x8d,0x35,0x0a,0x33,0x8a,0x00,0x48,0x8b,0x45,0xc8,0x44,
    0x8d,0x78,0x01,0x44,0x3b,0x7c,0x9e,0x04,0x0f,0x83,0x7b,0x01,0x00,0x00,0x48,0x8d,
    0x04,0x9e,0x48,0x83,0xc0,0x04,0x48,0x89,0x45,0xb0,0x45,0x31,0xe4,0x4c,0x8d,0x35,
    0x01,0x33,0x9e,0x00,0x4c,0x89,0x6d,0xb8,0x4c,0x89,0x65,0xd0,0x44,0x89,0xf8,0x48,
    0x8d,0x04,0x80,0x48,0x89,0x45,0xc0,0x4c,0x8d,0x24,0x86,0x49,0x83,0xc4,0x08,0x4c,
    0x8d,0x2d,0x5f,0x4e,0x02,0x00,0x31,0xdb,0x41,0x8b,0x3c,0x24,0x4c,0x01,0xf7,0x4c,
    0x89,0xee,0xe8,0x3e,0xbc,0xff,0xff,0x85,0xc0,0x74,0x70,0x48,0xff,0xc3,0x49,0x83,
    0xc5,0x14,0x48,0x83,0xfb,0x14,0x75,0xe0,0x83,0x7d,0xc8,0x01,0x48,0x8d,0x35,0x92,
    0x32,0x8a,0x00,0x0f,0x85,0x0d,0x01,0x00,0x00,0x48,0x8b,0x45,0xc0,0x48,0x8d,0x1c,
    0x86,0x45,0x8b,0x2c,0x24,0x4d,0x01,0xf5,0x4c,0x89,0xef,0x48,0x8d,0x35,0x1d,0x2c,
    0x02,0x00,0xe8,0xfe,0xbb,0xff,0xff,0x85,0xc0,0x74,0x6c,0x45,0x31,0xff,0x4c,0x8d,
    0x25,0x90,0x4f,0x02,0x00,0x4b,0x8d,0x34,0x3c,0x4c,0x89,0xef,0xe8,0xe4,0xbb,0xff,
    0xff,0x85,0xc0,0x0f,0x84,0x91,0x00,0x00,0x00,0x49,0x83,0xc7,0x1c,0x49,0x81,0xff,
    0xbc,0x02,0x00,0x00,0x75,0xdf,0xe9,0xbb,0x00,0x00,0x00,0x83,0x7d,0xc8,0x01,0x75,
    0x13,0x83,0xfb,0x14,0x48,0x8d,0x35,0x2a,0x32,0x8a,0x00,0x74,0x9c,0x83,0xfb,0x11,
    0x74,0x97,0xeb,0x10,0x83,0xfb,0x14,0x48,0x8d,0x35,0x17,0x32,0x8a,0x00,0x0f,0x84,
    0x92,0x00,0x00,0x00,0x4c,0x8b,0x6d,0xb8,0x45,0x89,0x7c,0x9d,0x00,0x4c,0x8b,0x65,
    0xd0,0x41,0x0f,0xab,0xdc,0xeb,0x67,0x83,0x3b,0x02,0x75,0x7a,0x41,0xff,0xc7,0x48,
    0x8d,0x35,0xef,0x31,0x8a,0x00,0x48,0x8b,0x45,0xc0,0x8b,0x44,0x86,0x04,0x41,0x39,
    0xc7,0x73,0x47,0x4c,0x8b,0x65,0xd0,0x44,0x89,0xf9,0x48,0x8d,0x14,0x89,0x8b,0x0c,
    0x96,0x83,0xf9,0x01,0x75,0x0a,0x44,0x8b,0x7c,0x96,0x04,0x41,0x39,0xc7,0x72,0xe7,
    0x31,0xc0,0x83,0xf9,0x01,0x0f,0x94,0xc0,0xeb,0x1a,0x43,0x8b,0x4c,0x27,0x18,0x8b,
    0x13,0x31,0xc0,0x0f,0xa3,0xd1,0x0f,0x92,0xc0,0x4c,0x8b,0x65,0xd0,0x48,0x8d,0x35,
    0xa1,0x31,0x8a,0x00,0x85,0xc0,0x75,0x06,0xeb,0x1c,0x4c,0x8b,0x65,0xd0,0x48,0x8b,
    0x45,0xc0,0x44,0x8b,0x7c,0x86,0x04,0x48,0x8b,0x45,0xb0,0x44,0x3b,0x38,0x0f,0x82,
    0xa4,0xfe,0xff,0xff,0xeb,0x03,0x45,0x31,0xe4,0x44,0x89,0xe0,0x48,0x83,0xc4,0x28,
    0x5b,0x41,0x5c,0x41,0x5d,0x41,0x5e,0x41,0x5f,0x5d,0xc3]⟩

theorem unpackFound : unpackCode.found image := sectionAt (by decide +kernel)

variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u origin : X86.State σ}

theorem x43fc (h : Cursor unpackCode origin s 0x43fc) :
    ∃ t, Cursor unpackCode origin t 0x43ff ∧
      gpr t = setReg (gpr s) 5 (gpr s 4) := by
  obtain ⟨t,go,e⟩ := exec h 0x43ff
    (mov_r64_r64_effect_step 0x1000043fc 0x48 0xe5 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x1000043fc 0x48 0xe5 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 5) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 5,.rip]; simp; exact ne) rfl

theorem x4408 (h : Cursor unpackCode origin s 0x4408) :
    ∃ t, Cursor unpackCode origin t 0x440c ∧
      gpr t = setReg (gpr s) 4 (gpr s 4 - 0x28) := by
  obtain ⟨t,go,e⟩ := exec h 0x440c
    (sub_r64_imm8_effect_step 0x100004408 0x48 0xec 0x28 (by decide) (by decide) (by decide))
    (sub_r64_imm8_effect_exact 0x100004408 0x48 0xec 0x28 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 4) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 4,.flags,.rip]; simp; exact ne) rfl

theorem x440c [DataModel σ] (h : Binary.Site unpackCode s 0x440c)
    (w : DataWritable s (gpr s 5 + (-56#64)) 8) :
    ∃ t, PutBlock s t 0x4410 (gpr s 5 + (-56#64)) (gpr s 7) := by
  refine putBlock (n := 64) h 0x4410 w (gpr s 7)
    (mov_m64_r64_effect_step_data 0x10000440c 0x48 (by decide) 7 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x10000440c 0x48 (by decide) 7 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM64R64Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM64R64Effect]) rfl)

theorem x4410 (h : Cursor unpackCode origin s 0x4410) :
    ∃ t, Cursor unpackCode origin t 0x4412 ∧
      gpr t = setReg (gpr s) 0 ((dword s 7).setWidth 64) := by
  obtain ⟨t,go,e⟩ := exec h 0x4412
    (mov_r32_r32_effect_step 0x100004410 0xf8 (by decide))
    (mov_r32_r32_effect_exact 0x100004410 0xf8 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem x4412 (h : Cursor unpackCode origin s 0x4412) :
    ∃ t, Cursor unpackCode origin t 0x4416 ∧
      gpr t = setReg (gpr s) 3 ((gpr s 0 + (gpr s 0 <<< (2 : Nat)) + 0)) := by
  obtain ⟨t,go,e⟩ := exec h 0x4416
    (lea_r64_effect_step 0x100004412 0x48 (by decide) 3 (.sib 0 (some 0) 2 .none) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100004412 0x48 (by decide) 3 (.sib 0 (some 0) 2 .none) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 3) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 3,.rip]; simp; exact ne) rfl

theorem x4416 (h : Cursor unpackCode origin s 0x4416) :
    ∃ t, Cursor unpackCode origin t 0x441d ∧
      gpr t = setReg (gpr s) 0 (0x1008a7750) := by
  obtain ⟨t,go,e⟩ := exec h 0x441d
    (lea_r64_effect_step 0x100004416 0x48 (by decide) 0 (.rip 0x8a3333) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100004416 0x48 (by decide) 0 (.rip 0x8a3333) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem x441d (h : Cursor unpackCode origin s 0x441d) :
    ∃ t, Cursor unpackCode origin t 0x4420 ∧
      gpr t = setReg (gpr s) 12 ((dword s 12 ^^^ dword s 12).setWidth 64) := by
  obtain ⟨t,go,e⟩ := exec h 0x4420
    (xor_r32_r32_rex_effect_step 0x10000441d 0x45 0xe4 (by decide) (by decide))
    (xor_r32_r32_rex_effect_exact 0x10000441d 0x45 0xe4 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 12) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 12,.flags,.rip]; simp; exact ne) rfl

theorem x4420 [DataModel σ] (h : Cursor unpackCode origin s 0x4420) (rd : DataReadable s (gpr s 0 + (gpr s 3 <<< (2 : Nat)) + 0) 4) :
    ∃ t, Cursor unpackCode origin t 0x4424 ∧
      gpr t = gpr s ∧
      cond t 5 = !(memLoad s.external (gpr s 0 + (gpr s 3 <<< (2 : Nat)) + 0) 32 == (0x1 : BitVec 32)) := by
  obtain ⟨t,go,e⟩ := exec h 0x4424
    (cmp_m32_imm8_effect_step_data 0x100004420 (.sib 0 (some 3) 2 .none) (by decide) (by decide) (by decide) 0x1)
    (cmp_m32_imm8_effect_exact_data 0x100004420 (.sib 0 (some 3) 2 .none) (by decide) (by decide) (by decide) 0x1)
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (memLoad s.external (gpr s 0 + (gpr s 3 <<< (2 : Nat)) + 0) 32) ((0x1 : BitVec 32)) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

theorem x4424 [DataModel σ] (h : Cursor unpackCode origin s 0x4424) :
    ∃ t, Cursor unpackCode origin t (if cond s 5 then 0x45d4 else 0x442a) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := exec h (if cond s 5 then 0x45d4 else 0x442a)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100004424)
      (jcc_rel32_effect_step 0x100004424 5 0x1aa) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100004424)
      (jcc_rel32_effect_exact 0x100004424 5 0x1aa) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0x45d4 else pcAt 0x442a) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x442a (h : Cursor unpackCode origin s 0x442a) :
    ∃ t, Cursor unpackCode origin t 0x442d ∧
      gpr t = setReg (gpr s) 13 (gpr s 6) := by
  obtain ⟨t,go,e⟩ := exec h 0x442d
    (mov_r64_r64_effect_step 0x10000442a 0x49 0xf5 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x10000442a 0x49 0xf5 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 13) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 13,.rip]; simp; exact ne) rfl

theorem x442d (h : Cursor unpackCode origin s 0x442d) :
    ∃ t, Cursor unpackCode origin t 0x4430 ∧
      gpr t = setReg (gpr s) 12 ((dword s 12 ^^^ dword s 12).setWidth 64) := by
  obtain ⟨t,go,e⟩ := exec h 0x4430
    (xor_r32_r32_rex_effect_step 0x10000442d 0x45 0xe4 (by decide) (by decide))
    (xor_r32_r32_rex_effect_exact 0x10000442d 0x45 0xe4 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 12) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 12,.flags,.rip]; simp; exact ne) rfl

theorem x4430 (h : Cursor unpackCode origin s 0x4430) :
    ∃ t, Cursor unpackCode origin t 0x4435 ∧
      gpr t = setReg (gpr s) 2 (((0x50 : BitVec 32)).setWidth 64) := by
  obtain ⟨t,go,e⟩ := exec h 0x4435
    (mov_r32_imm32_effect_step 0x100004430 0xba (by decide) 0x50)
    (mov_r32_imm32_effect_exact 0x100004430 0xba (by decide) 0x50)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem x4435 (h : Cursor unpackCode origin s 0x4435) :
    ∃ t, Cursor unpackCode origin t 0x4438 ∧
      gpr t = setReg (gpr s) 7 (gpr s 6) := by
  obtain ⟨t,go,e⟩ := exec h 0x4438
    (mov_r64_r64_effect_step 0x100004435 0x48 0xf7 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100004435 0x48 0xf7 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem x4438 (h : Cursor unpackCode origin s 0x4438) :
    ∃ t, Cursor unpackCode origin t 0x443a ∧
      gpr t = setReg (gpr s) 6 ((dword s 6 ^^^ dword s 6).setWidth 64) := by
  obtain ⟨t,go,e⟩ := exec h 0x443a
    (xor_r32_r32_effect_step 0x100004438 0xf6 (by decide))
    (xor_r32_r32_effect_exact 0x100004438 0xf6 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.flags,.rip]; simp; exact ne) rfl

theorem x443a [DataModel σ] [StackModel σ] (h : Binary.Site unpackCode s 0x443a)
    (w : DataWritable s (pushAddr s) 8) : ∃ t, Pushed s t 0x82 (pcAt 0x443f) :=
  h.direct w 0x82 0x443f 0xffffbc43 rfl rfl rfl rfl (by decide)

theorem x443f (h : Cursor unpackCode origin s 0x443f) :
    ∃ t, Cursor unpackCode origin t 0x4446 ∧
      gpr t = setReg (gpr s) 6 (0x1008a7750) := by
  obtain ⟨t,go,e⟩ := exec h 0x4446
    (lea_r64_effect_step 0x10000443f 0x48 (by decide) 6 (.rip 0x8a330a) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x10000443f 0x48 (by decide) 6 (.rip 0x8a330a) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem x4446 [DataModel σ] (h : Cursor unpackCode origin s 0x4446) (rd : DataReadable s (gpr s 5 + (-56#64)) 8) :
    ∃ t, Cursor unpackCode origin t 0x444a ∧
      gpr t = setReg (gpr s) 0 (memLoad s.external (gpr s 5 + (-56#64)) 64) := by
  obtain ⟨t,go,e⟩ := exec h 0x444a
    (mov_r64_m64_effect_step_data 0x100004446 0x48 (by decide) 0 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x100004446 0x48 (by decide) 0 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem x444a (h : Cursor unpackCode origin s 0x444a) :
    ∃ t, Cursor unpackCode origin t 0x444e ∧
      gpr t = setReg (gpr s) 15 (((gpr s 0 + 0x1).setWidth 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := exec h 0x444e
    (lea_r32_rex_effect_step 0x10000444a 0x44 (by decide) 7 (.base 0 (.d8 0x1)) (by decide) (by decide) (by decide))
    (lea_r32_rex_effect_exact 0x10000444a 0x44 (by decide) 7 (.base 0 (.d8 0x1)) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 15) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 15,.rip]; simp; exact ne) rfl

theorem x444e [DataModel σ] (h : Cursor unpackCode origin s 0x444e) (rd : DataReadable s (gpr s 6 + (gpr s 3 <<< (2 : Nat)) + 0x4) 4) :
    ∃ t, Cursor unpackCode origin t 0x4453 ∧
      gpr t = gpr s ∧
      cond t 3 = !decide ((dword s 15).toNat < (memLoad s.external (gpr s 6 + (gpr s 3 <<< (2 : Nat)) + 0x4) 32).toNat) := by
  obtain ⟨t,go,e⟩ := exec h 0x4453
    (cmp_r32_m32_rex_effect_step_data 0x10000444e 0x44 (by decide) 7 (.sib 6 (some 3) 2 (.d8 0x4)) (by decide) (by decide) (by decide))
    (cmp_r32_m32_rex_effect_exact_data 0x10000444e 0x44 (by decide) 7 (.sib 6 (some 3) 2 (.d8 0x4)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 15) (memLoad s.external (gpr s 6 + (gpr s 3 <<< (2 : Nat)) + 0x4) 32) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_3,f,Refine.cmpSpec_CF]

theorem x4453 [DataModel σ] (h : Cursor unpackCode origin s 0x4453) :
    ∃ t, Cursor unpackCode origin t (if cond s 3 then 0x45d4 else 0x4459) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := exec h (if cond s 3 then 0x45d4 else 0x4459)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100004453)
      (jcc_rel32_effect_step 0x100004453 3 0x17b) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100004453)
      (jcc_rel32_effect_exact 0x100004453 3 0x17b) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 3 then pcAt 0x45d4 else pcAt 0x4459) = _; cases cond s 3 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x4459 (h : Cursor unpackCode origin s 0x4459) :
    ∃ t, Cursor unpackCode origin t 0x445d ∧
      gpr t = setReg (gpr s) 0 ((gpr s 6 + (gpr s 3 <<< (2 : Nat)) + 0)) := by
  obtain ⟨t,go,e⟩ := exec h 0x445d
    (lea_r64_effect_step 0x100004459 0x48 (by decide) 0 (.sib 6 (some 3) 2 .none) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100004459 0x48 (by decide) 0 (.sib 6 (some 3) 2 .none) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem x445d (h : Cursor unpackCode origin s 0x445d) :
    ∃ t, Cursor unpackCode origin t 0x4461 ∧
      gpr t = setReg (gpr s) 0 (gpr s 0 + 0x4) := by
  obtain ⟨t,go,e⟩ := exec h 0x4461
    (add_r64_imm8_effect_step 0x10000445d 0x48 0xc0 0x4 (by decide) (by decide) (by decide))
    (add_r64_imm8_effect_exact 0x10000445d 0x48 0xc0 0x4 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem x4461 [DataModel σ] (h : Binary.Site unpackCode s 0x4461)
    (w : DataWritable s (gpr s 5 + (-80#64)) 8) :
    ∃ t, PutBlock s t 0x4465 (gpr s 5 + (-80#64)) (gpr s 0) := by
  refine putBlock (n := 64) h 0x4465 w (gpr s 0)
    (mov_m64_r64_effect_step_data 0x100004461 0x48 (by decide) 0 (.base 5 (.d8 0xb0)) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x100004461 0x48 (by decide) 0 (.base 5 (.d8 0xb0)) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM64R64Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM64R64Effect]) rfl)

theorem x4465 (h : Cursor unpackCode origin s 0x4465) :
    ∃ t, Cursor unpackCode origin t 0x4468 ∧
      gpr t = setReg (gpr s) 12 ((dword s 12 ^^^ dword s 12).setWidth 64) := by
  obtain ⟨t,go,e⟩ := exec h 0x4468
    (xor_r32_r32_rex_effect_step 0x100004465 0x45 0xe4 (by decide) (by decide))
    (xor_r32_r32_rex_effect_exact 0x100004465 0x45 0xe4 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 12) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 12,.flags,.rip]; simp; exact ne) rfl

theorem x4468 (h : Cursor unpackCode origin s 0x4468) :
    ∃ t, Cursor unpackCode origin t 0x446f ∧
      gpr t = setReg (gpr s) 14 (0x1009e7770) := by
  obtain ⟨t,go,e⟩ := exec h 0x446f
    (lea_r64_effect_step 0x100004468 0x4c (by decide) 6 (.rip 0x9e3301) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100004468 0x4c (by decide) 6 (.rip 0x9e3301) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 14) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 14,.rip]; simp; exact ne) rfl

theorem x446f [DataModel σ] (h : Binary.Site unpackCode s 0x446f)
    (w : DataWritable s (gpr s 5 + (-72#64)) 8) :
    ∃ t, PutBlock s t 0x4473 (gpr s 5 + (-72#64)) (gpr s 13) := by
  refine putBlock (n := 64) h 0x4473 w (gpr s 13)
    (mov_m64_r64_effect_step_data 0x10000446f 0x4c (by decide) 5 (.base 5 (.d8 0xb8)) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x10000446f 0x4c (by decide) 5 (.base 5 (.d8 0xb8)) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM64R64Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM64R64Effect]) rfl)

theorem x4473 [DataModel σ] (h : Binary.Site unpackCode s 0x4473)
    (w : DataWritable s (gpr s 5 + (-48#64)) 8) :
    ∃ t, PutBlock s t 0x4477 (gpr s 5 + (-48#64)) (gpr s 12) := by
  refine putBlock (n := 64) h 0x4477 w (gpr s 12)
    (mov_m64_r64_effect_step_data 0x100004473 0x4c (by decide) 4 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x100004473 0x4c (by decide) 4 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM64R64Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM64R64Effect]) rfl)

theorem x4477 (h : Cursor unpackCode origin s 0x4477) :
    ∃ t, Cursor unpackCode origin t 0x447a ∧
      gpr t = setReg (gpr s) 0 ((dword s 15).setWidth 64) := by
  obtain ⟨t,go,e⟩ := exec h 0x447a
    (mov_r32_r32_rex_effect_step 0x100004477 0x44 0xf8 (by decide) (by decide))
    (mov_r32_r32_rex_effect_exact 0x100004477 0x44 0xf8 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem x447a (h : Cursor unpackCode origin s 0x447a) :
    ∃ t, Cursor unpackCode origin t 0x447e ∧
      gpr t = setReg (gpr s) 0 ((gpr s 0 + (gpr s 0 <<< (2 : Nat)) + 0)) := by
  obtain ⟨t,go,e⟩ := exec h 0x447e
    (lea_r64_effect_step 0x10000447a 0x48 (by decide) 0 (.sib 0 (some 0) 2 .none) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x10000447a 0x48 (by decide) 0 (.sib 0 (some 0) 2 .none) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem x447e [DataModel σ] (h : Binary.Site unpackCode s 0x447e)
    (w : DataWritable s (gpr s 5 + (-64#64)) 8) :
    ∃ t, PutBlock s t 0x4482 (gpr s 5 + (-64#64)) (gpr s 0) := by
  refine putBlock (n := 64) h 0x4482 w (gpr s 0)
    (mov_m64_r64_effect_step_data 0x10000447e 0x48 (by decide) 0 (.base 5 (.d8 0xc0)) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x10000447e 0x48 (by decide) 0 (.base 5 (.d8 0xc0)) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM64R64Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM64R64Effect]) rfl)

theorem x4482 (h : Cursor unpackCode origin s 0x4482) :
    ∃ t, Cursor unpackCode origin t 0x4486 ∧
      gpr t = setReg (gpr s) 12 ((gpr s 6 + (gpr s 0 <<< (2 : Nat)) + 0)) := by
  obtain ⟨t,go,e⟩ := exec h 0x4486
    (lea_r64_effect_step 0x100004482 0x4c (by decide) 4 (.sib 6 (some 0) 2 .none) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100004482 0x4c (by decide) 4 (.sib 6 (some 0) 2 .none) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 12) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 12,.rip]; simp; exact ne) rfl

theorem x4486 (h : Cursor unpackCode origin s 0x4486) :
    ∃ t, Cursor unpackCode origin t 0x448a ∧
      gpr t = setReg (gpr s) 12 (gpr s 12 + 0x8) := by
  obtain ⟨t,go,e⟩ := exec h 0x448a
    (add_r64_imm8_effect_step 0x100004486 0x49 0xc4 0x8 (by decide) (by decide) (by decide))
    (add_r64_imm8_effect_exact 0x100004486 0x49 0xc4 0x8 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 12) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 12,.flags,.rip]; simp; exact ne) rfl

theorem x448a (h : Cursor unpackCode origin s 0x448a) :
    ∃ t, Cursor unpackCode origin t 0x4491 ∧
      gpr t = setReg (gpr s) 13 (0x1000292f0) := by
  obtain ⟨t,go,e⟩ := exec h 0x4491
    (lea_r64_effect_step 0x10000448a 0x4c (by decide) 5 (.rip 0x24e5f) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x10000448a 0x4c (by decide) 5 (.rip 0x24e5f) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 13) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 13,.rip]; simp; exact ne) rfl

theorem x4491 (h : Cursor unpackCode origin s 0x4491) :
    ∃ t, Cursor unpackCode origin t 0x4493 ∧
      gpr t = setReg (gpr s) 3 ((dword s 3 ^^^ dword s 3).setWidth 64) := by
  obtain ⟨t,go,e⟩ := exec h 0x4493
    (xor_r32_r32_effect_step 0x100004491 0xdb (by decide))
    (xor_r32_r32_effect_exact 0x100004491 0xdb (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 3) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 3,.flags,.rip]; simp; exact ne) rfl

theorem x4493 [DataModel σ] (h : Cursor unpackCode origin s 0x4493) (rd : DataReadable s (gpr s 12 + 0) 4) :
    ∃ t, Cursor unpackCode origin t 0x4497 ∧
      gpr t = setReg (gpr s) 7 ((memLoad s.external (gpr s 12 + 0) 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := exec h 0x4497
    (mov_r32_m32_effect_step_data 0x100004493 0x41 (by decide) 7 (.sib 12 none 0 .none) (by decide) (by decide) (by decide))
    (mov_r32_m32_effect_exact_data 0x100004493 0x41 (by decide) 7 (.sib 12 none 0 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem x4497 (h : Cursor unpackCode origin s 0x4497) :
    ∃ t, Cursor unpackCode origin t 0x449a ∧
      gpr t = setReg (gpr s) 7 (gpr s 7 + gpr s 14) := by
  obtain ⟨t,go,e⟩ := exec h 0x449a
    (add_r64_r64_effect_step 0x100004497 0x4c 0xf7 (by decide) (by decide))
    (add_r64_r64_effect_exact 0x100004497 0x4c 0xf7 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.flags,.rip]; simp; exact ne) rfl

theorem x449a (h : Cursor unpackCode origin s 0x449a) :
    ∃ t, Cursor unpackCode origin t 0x449d ∧
      gpr t = setReg (gpr s) 6 (gpr s 13) := by
  obtain ⟨t,go,e⟩ := exec h 0x449d
    (mov_r64_r64_effect_step 0x10000449a 0x4c 0xee (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x10000449a 0x4c 0xee (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem x449d [DataModel σ] [StackModel σ] (h : Binary.Site unpackCode s 0x449d)
    (w : DataWritable s (pushAddr s) 8) : ∃ t, Pushed s t 0xe0 (pcAt 0x44a2) :=
  h.direct w 0xe0 0x44a2 0xffffbc3e rfl rfl rfl rfl (by decide)

theorem x44a2 (h : Cursor unpackCode origin s 0x44a2) :
    ∃ t, Cursor unpackCode origin t 0x44a4 ∧
      gpr t = gpr s ∧
      cond t 4 = (dword s 0 == 0) := by
  obtain ⟨t,go,e⟩ := exec h 0x44a4
    (test_r32_r32_effect_step 0x1000044a2 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x1000044a2 0xc0 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((dword s 0 &&& dword s 0) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,f,BitVec.and_self]

theorem x44a4 [DataModel σ] (h : Cursor unpackCode origin s 0x44a4) :
    ∃ t, Cursor unpackCode origin t (if cond s 4 then 0x4516 else 0x44a6) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := exec h (if cond s 4 then 0x4516 else 0x44a6)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000044a4)
      (jcc_rel8_effect_step 0x1000044a4 4 0x70) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000044a4)
      (jcc_rel8_effect_exact 0x1000044a4 4 0x70) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x4516 else pcAt 0x44a6) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x44a6 (h : Cursor unpackCode origin s 0x44a6) :
    ∃ t, Cursor unpackCode origin t 0x44a9 ∧
      gpr t = setReg (gpr s) 3 (gpr s 3 + 1) := by
  obtain ⟨t,go,e⟩ := exec h 0x44a9
    (inc_r64_effect_step 0x1000044a6 0x48 0xc3 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x1000044a6 0x48 0xc3 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 3) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 3,.flags,.rip]; simp; exact ne) rfl

theorem x44a9 (h : Cursor unpackCode origin s 0x44a9) :
    ∃ t, Cursor unpackCode origin t 0x44ad ∧
      gpr t = setReg (gpr s) 13 (gpr s 13 + 0x14) := by
  obtain ⟨t,go,e⟩ := exec h 0x44ad
    (add_r64_imm8_effect_step 0x1000044a9 0x49 0xc5 0x14 (by decide) (by decide) (by decide))
    (add_r64_imm8_effect_exact 0x1000044a9 0x49 0xc5 0x14 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 13) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 13,.flags,.rip]; simp; exact ne) rfl

theorem x44ad (h : Cursor unpackCode origin s 0x44ad) :
    ∃ t, Cursor unpackCode origin t 0x44b1 ∧
      gpr t = gpr s ∧
      cond t 5 = !(gpr s 3 == (0x14 : Word)) := by
  obtain ⟨t,go,e⟩ := exec h 0x44b1
    (cmp_r64_imm8_effect_step 0x1000044ad 0x48 0xfb 0x14 (by decide) (by decide) (by decide))
    (cmp_r64_imm8_effect_exact 0x1000044ad 0x48 0xfb 0x14 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (gpr s 3) ((0x14 : Word)) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

theorem x44b1 [DataModel σ] (h : Cursor unpackCode origin s 0x44b1) :
    ∃ t, Cursor unpackCode origin t (if cond s 5 then 0x4493 else 0x44b3) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := exec h (if cond s 5 then 0x4493 else 0x44b3)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000044b1)
      (jcc_rel8_effect_step 0x1000044b1 5 0xe0) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000044b1)
      (jcc_rel8_effect_exact 0x1000044b1 5 0xe0) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0x4493 else pcAt 0x44b3) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x44b3 [DataModel σ] (h : Cursor unpackCode origin s 0x44b3) (rd : DataReadable s (gpr s 5 + (-56#64)) 4) :
    ∃ t, Cursor unpackCode origin t 0x44b7 ∧
      gpr t = gpr s ∧
      cond t 5 = !(memLoad s.external (gpr s 5 + (-56#64)) 32 == (0x1 : BitVec 32)) := by
  obtain ⟨t,go,e⟩ := exec h 0x44b7
    (cmp_m32_imm8_effect_step_data 0x1000044b3 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide) 0x1)
    (cmp_m32_imm8_effect_exact_data 0x1000044b3 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide) 0x1)
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (memLoad s.external (gpr s 5 + (-56#64)) 32) ((0x1 : BitVec 32)) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

theorem x44b7 (h : Cursor unpackCode origin s 0x44b7) :
    ∃ t, Cursor unpackCode origin t 0x44be ∧
      gpr t = setReg (gpr s) 6 (0x1008a7750) ∧ cond t 5 = cond s 5 := by
  obtain ⟨t,go,e⟩ := exec h 0x44be
    (lea_r64_effect_step 0x1000044b7 0x48 (by decide) 6 (.rip 0x8a3292) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x1000044b7 0x48 (by decide) 6 (.rip 0x8a3292) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · refine written (t := t) (s := s) (d := 6) e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl
  · have f : CoreTransfer.status t = CoreTransfer.status s :=
      e.agrees.agree .flags (by change _ ∉ [Component.reg 6,.rip]; decide) rfl
    rw [CoreTransfer.cond,CoreTransfer.cond,f]

theorem x44be [DataModel σ] (h : Cursor unpackCode origin s 0x44be) :
    ∃ t, Cursor unpackCode origin t (if cond s 5 then 0x45d1 else 0x44c4) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := exec h (if cond s 5 then 0x45d1 else 0x44c4)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000044be)
      (jcc_rel32_effect_step 0x1000044be 5 0x10d) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000044be)
      (jcc_rel32_effect_exact 0x1000044be 5 0x10d) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0x45d1 else pcAt 0x44c4) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x44c4 [DataModel σ] (h : Cursor unpackCode origin s 0x44c4) (rd : DataReadable s (gpr s 5 + (-64#64)) 8) :
    ∃ t, Cursor unpackCode origin t 0x44c8 ∧
      gpr t = setReg (gpr s) 0 (memLoad s.external (gpr s 5 + (-64#64)) 64) := by
  obtain ⟨t,go,e⟩ := exec h 0x44c8
    (mov_r64_m64_effect_step_data 0x1000044c4 0x48 (by decide) 0 (.base 5 (.d8 0xc0)) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x1000044c4 0x48 (by decide) 0 (.base 5 (.d8 0xc0)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem x44c8 (h : Cursor unpackCode origin s 0x44c8) :
    ∃ t, Cursor unpackCode origin t 0x44cc ∧
      gpr t = setReg (gpr s) 3 ((gpr s 6 + (gpr s 0 <<< (2 : Nat)) + 0)) := by
  obtain ⟨t,go,e⟩ := exec h 0x44cc
    (lea_r64_effect_step 0x1000044c8 0x48 (by decide) 3 (.sib 6 (some 0) 2 .none) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x1000044c8 0x48 (by decide) 3 (.sib 6 (some 0) 2 .none) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 3) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 3,.rip]; simp; exact ne) rfl

theorem x44cc [DataModel σ] (h : Cursor unpackCode origin s 0x44cc) (rd : DataReadable s (gpr s 12 + 0) 4) :
    ∃ t, Cursor unpackCode origin t 0x44d0 ∧
      gpr t = setReg (gpr s) 13 ((memLoad s.external (gpr s 12 + 0) 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := exec h 0x44d0
    (mov_r32_m32_effect_step_data 0x1000044cc 0x45 (by decide) 5 (.sib 12 none 0 .none) (by decide) (by decide) (by decide))
    (mov_r32_m32_effect_exact_data 0x1000044cc 0x45 (by decide) 5 (.sib 12 none 0 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 13) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 13,.rip]; simp; exact ne) rfl

theorem x44d0 (h : Cursor unpackCode origin s 0x44d0) :
    ∃ t, Cursor unpackCode origin t 0x44d3 ∧
      gpr t = setReg (gpr s) 13 (gpr s 13 + gpr s 14) := by
  obtain ⟨t,go,e⟩ := exec h 0x44d3
    (add_r64_r64_effect_step 0x1000044d0 0x4d 0xf5 (by decide) (by decide))
    (add_r64_r64_effect_exact 0x1000044d0 0x4d 0xf5 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 13) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 13,.flags,.rip]; simp; exact ne) rfl

theorem x44d3 (h : Cursor unpackCode origin s 0x44d3) :
    ∃ t, Cursor unpackCode origin t 0x44d6 ∧
      gpr t = setReg (gpr s) 7 (gpr s 13) := by
  obtain ⟨t,go,e⟩ := exec h 0x44d6
    (mov_r64_r64_effect_step 0x1000044d3 0x4c 0xef (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x1000044d3 0x4c 0xef (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem x44d6 (h : Cursor unpackCode origin s 0x44d6) :
    ∃ t, Cursor unpackCode origin t 0x44dd ∧
      gpr t = setReg (gpr s) 6 (0x1000270fa) := by
  obtain ⟨t,go,e⟩ := exec h 0x44dd
    (lea_r64_effect_step 0x1000044d6 0x48 (by decide) 6 (.rip 0x22c1d) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x1000044d6 0x48 (by decide) 6 (.rip 0x22c1d) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem x44dd [DataModel σ] [StackModel σ] (h : Binary.Site unpackCode s 0x44dd)
    (w : DataWritable s (pushAddr s) 8) : ∃ t, Pushed s t 0xe0 (pcAt 0x44e2) :=
  h.direct w 0xe0 0x44e2 0xffffbbfe rfl rfl rfl rfl (by decide)

theorem x44e2 (h : Cursor unpackCode origin s 0x44e2) :
    ∃ t, Cursor unpackCode origin t 0x44e4 ∧
      gpr t = gpr s ∧
      cond t 4 = (dword s 0 == 0) := by
  obtain ⟨t,go,e⟩ := exec h 0x44e4
    (test_r32_r32_effect_step 0x1000044e2 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x1000044e2 0xc0 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((dword s 0 &&& dword s 0) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,f,BitVec.and_self]

theorem x44e4 [DataModel σ] (h : Cursor unpackCode origin s 0x44e4) :
    ∃ t, Cursor unpackCode origin t (if cond s 4 then 0x4552 else 0x44e6) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := exec h (if cond s 4 then 0x4552 else 0x44e6)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000044e4)
      (jcc_rel8_effect_step 0x1000044e4 4 0x6c) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000044e4)
      (jcc_rel8_effect_exact 0x1000044e4 4 0x6c) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x4552 else pcAt 0x44e6) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x44e6 (h : Cursor unpackCode origin s 0x44e6) :
    ∃ t, Cursor unpackCode origin t 0x44e9 ∧
      gpr t = setReg (gpr s) 15 ((dword s 15 ^^^ dword s 15).setWidth 64) := by
  obtain ⟨t,go,e⟩ := exec h 0x44e9
    (xor_r32_r32_rex_effect_step 0x1000044e6 0x45 0xff (by decide) (by decide))
    (xor_r32_r32_rex_effect_exact 0x1000044e6 0x45 0xff (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 15) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 15,.flags,.rip]; simp; exact ne) rfl

theorem x44e9 (h : Cursor unpackCode origin s 0x44e9) :
    ∃ t, Cursor unpackCode origin t 0x44f0 ∧
      gpr t = setReg (gpr s) 12 (0x100029480) := by
  obtain ⟨t,go,e⟩ := exec h 0x44f0
    (lea_r64_effect_step 0x1000044e9 0x4c (by decide) 4 (.rip 0x24f90) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x1000044e9 0x4c (by decide) 4 (.rip 0x24f90) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 12) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 12,.rip]; simp; exact ne) rfl

theorem x44f0 (h : Cursor unpackCode origin s 0x44f0) :
    ∃ t, Cursor unpackCode origin t 0x44f4 ∧
      gpr t = setReg (gpr s) 6 ((gpr s 12 + (gpr s 15 <<< (0 : Nat)) + 0)) := by
  obtain ⟨t,go,e⟩ := exec h 0x44f4
    (lea_r64_effect_step 0x1000044f0 0x4b (by decide) 6 (.sib 12 (some 15) 0 .none) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x1000044f0 0x4b (by decide) 6 (.sib 12 (some 15) 0 .none) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem x44f4 (h : Cursor unpackCode origin s 0x44f4) :
    ∃ t, Cursor unpackCode origin t 0x44f7 ∧
      gpr t = setReg (gpr s) 7 (gpr s 13) := by
  obtain ⟨t,go,e⟩ := exec h 0x44f7
    (mov_r64_r64_effect_step 0x1000044f4 0x4c 0xef (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x1000044f4 0x4c 0xef (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem x44f7 [DataModel σ] [StackModel σ] (h : Binary.Site unpackCode s 0x44f7)
    (w : DataWritable s (pushAddr s) 8) : ∃ t, Pushed s t 0xe0 (pcAt 0x44fc) :=
  h.direct w 0xe0 0x44fc 0xffffbbe4 rfl rfl rfl rfl (by decide)

theorem x44fc (h : Cursor unpackCode origin s 0x44fc) :
    ∃ t, Cursor unpackCode origin t 0x44fe ∧
      gpr t = gpr s ∧
      cond t 4 = (dword s 0 == 0) := by
  obtain ⟨t,go,e⟩ := exec h 0x44fe
    (test_r32_r32_effect_step 0x1000044fc 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x1000044fc 0xc0 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((dword s 0 &&& dword s 0) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,f,BitVec.and_self]

theorem x44fe [DataModel σ] (h : Cursor unpackCode origin s 0x44fe) :
    ∃ t, Cursor unpackCode origin t (if cond s 4 then 0x4595 else 0x4504) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := exec h (if cond s 4 then 0x4595 else 0x4504)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000044fe)
      (jcc_rel32_effect_step 0x1000044fe 4 0x91) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000044fe)
      (jcc_rel32_effect_exact 0x1000044fe 4 0x91) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x4595 else pcAt 0x4504) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x4504 (h : Cursor unpackCode origin s 0x4504) :
    ∃ t, Cursor unpackCode origin t 0x4508 ∧
      gpr t = setReg (gpr s) 15 (gpr s 15 + 0x1c) := by
  obtain ⟨t,go,e⟩ := exec h 0x4508
    (add_r64_imm8_effect_step 0x100004504 0x49 0xc7 0x1c (by decide) (by decide) (by decide))
    (add_r64_imm8_effect_exact 0x100004504 0x49 0xc7 0x1c (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 15) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 15,.flags,.rip]; simp; exact ne) rfl

theorem x4508 (h : Cursor unpackCode origin s 0x4508) :
    ∃ t, Cursor unpackCode origin t 0x450f ∧
      gpr t = gpr s ∧
      cond t 5 = !(gpr s 15 == (0x2bc : Word)) := by
  obtain ⟨t,go,e⟩ := exec h 0x450f
    (cmp_r64_imm32_effect_step 0x100004508 0x49 0xff 0x2bc (by decide) (by decide) (by decide))
    (cmp_r64_imm32_effect_exact 0x100004508 0x49 0xff 0x2bc (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (gpr s 15) ((0x2bc : Word)) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

theorem x450f [DataModel σ] (h : Cursor unpackCode origin s 0x450f) :
    ∃ t, Cursor unpackCode origin t (if cond s 5 then 0x44f0 else 0x4511) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := exec h (if cond s 5 then 0x44f0 else 0x4511)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000450f)
      (jcc_rel8_effect_step 0x10000450f 5 0xdf) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000450f)
      (jcc_rel8_effect_exact 0x10000450f 5 0xdf) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0x44f0 else pcAt 0x4511) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x4511 [DataModel σ] [StackModel σ] (h : Cursor unpackCode origin s 0x4511) :
    ∃ t, Cursor unpackCode origin t 0x45d1 ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := exec h 0x45d1
    (jmp_rel32_effect_step_data 0x100004511 0xbb (Nat.lt_of_lt_of_le (by decide) h.wide))
    (jmp_rel32_effect_exact_data 0x100004511 0xbb (Nat.lt_of_lt_of_le (by decide) h.wide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x4516 [DataModel σ] (h : Cursor unpackCode origin s 0x4516) (rd : DataReadable s (gpr s 5 + (-56#64)) 4) :
    ∃ t, Cursor unpackCode origin t 0x451a ∧
      gpr t = gpr s ∧
      cond t 5 = !(memLoad s.external (gpr s 5 + (-56#64)) 32 == (0x1 : BitVec 32)) := by
  obtain ⟨t,go,e⟩ := exec h 0x451a
    (cmp_m32_imm8_effect_step_data 0x100004516 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide) 0x1)
    (cmp_m32_imm8_effect_exact_data 0x100004516 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide) 0x1)
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (memLoad s.external (gpr s 5 + (-56#64)) 32) ((0x1 : BitVec 32)) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

theorem x451a [DataModel σ] (h : Cursor unpackCode origin s 0x451a) :
    ∃ t, Cursor unpackCode origin t (if cond s 5 then 0x452f else 0x451c) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := exec h (if cond s 5 then 0x452f else 0x451c)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000451a)
      (jcc_rel8_effect_step 0x10000451a 5 0x13) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000451a)
      (jcc_rel8_effect_exact 0x10000451a 5 0x13) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0x452f else pcAt 0x451c) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x451c (h : Cursor unpackCode origin s 0x451c) :
    ∃ t, Cursor unpackCode origin t 0x451f ∧
      gpr t = gpr s ∧
      cond t 4 = (dword s 3 == (0x14 : BitVec 32)) := by
  obtain ⟨t,go,e⟩ := exec h 0x451f
    (cmp_r32_imm8_effect_step 0x10000451c 0xfb 0x14 (by decide) (by decide))
    (cmp_r32_imm8_effect_exact 0x10000451c 0xfb 0x14 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 3) ((0x14 : BitVec 32)) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF]

theorem x451f (h : Cursor unpackCode origin s 0x451f) :
    ∃ t, Cursor unpackCode origin t 0x4526 ∧
      gpr t = setReg (gpr s) 6 (0x1008a7750) ∧ cond t 4 = cond s 4 := by
  obtain ⟨t,go,e⟩ := exec h 0x4526
    (lea_r64_effect_step 0x10000451f 0x48 (by decide) 6 (.rip 0x8a322a) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x10000451f 0x48 (by decide) 6 (.rip 0x8a322a) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · refine written (t := t) (s := s) (d := 6) e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl
  · have f : CoreTransfer.status t = CoreTransfer.status s :=
      e.agrees.agree .flags (by change _ ∉ [Component.reg 6,.rip]; decide) rfl
    rw [CoreTransfer.cond,CoreTransfer.cond,f]

theorem x4526 [DataModel σ] (h : Cursor unpackCode origin s 0x4526) :
    ∃ t, Cursor unpackCode origin t (if cond s 4 then 0x44c4 else 0x4528) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := exec h (if cond s 4 then 0x44c4 else 0x4528)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100004526)
      (jcc_rel8_effect_step 0x100004526 4 0x9c) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100004526)
      (jcc_rel8_effect_exact 0x100004526 4 0x9c) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x44c4 else pcAt 0x4528) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x4528 (h : Cursor unpackCode origin s 0x4528) :
    ∃ t, Cursor unpackCode origin t 0x452b ∧
      gpr t = gpr s ∧
      cond t 4 = (dword s 3 == (0x11 : BitVec 32)) := by
  obtain ⟨t,go,e⟩ := exec h 0x452b
    (cmp_r32_imm8_effect_step 0x100004528 0xfb 0x11 (by decide) (by decide))
    (cmp_r32_imm8_effect_exact 0x100004528 0xfb 0x11 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 3) ((0x11 : BitVec 32)) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF]

theorem x452b [DataModel σ] (h : Cursor unpackCode origin s 0x452b) :
    ∃ t, Cursor unpackCode origin t (if cond s 4 then 0x44c4 else 0x452d) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := exec h (if cond s 4 then 0x44c4 else 0x452d)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000452b)
      (jcc_rel8_effect_step 0x10000452b 4 0x97) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000452b)
      (jcc_rel8_effect_exact 0x10000452b 4 0x97) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x44c4 else pcAt 0x452d) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x452d [DataModel σ] [StackModel σ] (h : Cursor unpackCode origin s 0x452d) :
    ∃ t, Cursor unpackCode origin t 0x453f ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := exec h 0x453f
    (jmp_rel8_effect_step_data 0x10000452d 0x10 (Nat.lt_of_lt_of_le (by decide) h.wide))
    (jmp_rel8_effect_exact_data 0x10000452d 0x10 (Nat.lt_of_lt_of_le (by decide) h.wide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x452f (h : Cursor unpackCode origin s 0x452f) :
    ∃ t, Cursor unpackCode origin t 0x4532 ∧
      gpr t = gpr s ∧
      cond t 4 = (dword s 3 == (0x14 : BitVec 32)) := by
  obtain ⟨t,go,e⟩ := exec h 0x4532
    (cmp_r32_imm8_effect_step 0x10000452f 0xfb 0x14 (by decide) (by decide))
    (cmp_r32_imm8_effect_exact 0x10000452f 0xfb 0x14 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 3) ((0x14 : BitVec 32)) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF]

theorem x4532 (h : Cursor unpackCode origin s 0x4532) :
    ∃ t, Cursor unpackCode origin t 0x4539 ∧
      gpr t = setReg (gpr s) 6 (0x1008a7750) ∧ cond t 4 = cond s 4 := by
  obtain ⟨t,go,e⟩ := exec h 0x4539
    (lea_r64_effect_step 0x100004532 0x48 (by decide) 6 (.rip 0x8a3217) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100004532 0x48 (by decide) 6 (.rip 0x8a3217) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · refine written (t := t) (s := s) (d := 6) e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl
  · have f : CoreTransfer.status t = CoreTransfer.status s :=
      e.agrees.agree .flags (by change _ ∉ [Component.reg 6,.rip]; decide) rfl
    rw [CoreTransfer.cond,CoreTransfer.cond,f]

theorem x4539 [DataModel σ] (h : Cursor unpackCode origin s 0x4539) :
    ∃ t, Cursor unpackCode origin t (if cond s 4 then 0x45d1 else 0x453f) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := exec h (if cond s 4 then 0x45d1 else 0x453f)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100004539)
      (jcc_rel32_effect_step 0x100004539 4 0x92) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100004539)
      (jcc_rel32_effect_exact 0x100004539 4 0x92) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x45d1 else pcAt 0x453f) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x453f [DataModel σ] (h : Cursor unpackCode origin s 0x453f) (rd : DataReadable s (gpr s 5 + (-72#64)) 8) :
    ∃ t, Cursor unpackCode origin t 0x4543 ∧
      gpr t = setReg (gpr s) 13 (memLoad s.external (gpr s 5 + (-72#64)) 64) := by
  obtain ⟨t,go,e⟩ := exec h 0x4543
    (mov_r64_m64_effect_step_data 0x10000453f 0x4c (by decide) 5 (.base 5 (.d8 0xb8)) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x10000453f 0x4c (by decide) 5 (.base 5 (.d8 0xb8)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 13) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 13,.rip]; simp; exact ne) rfl

theorem x4543 [DataModel σ] (h : Binary.Site unpackCode s 0x4543)
    (w : DataWritable s (gpr s 13 + (gpr s 3 <<< (2 : Nat)) + 0x0) 4) :
    ∃ t, PutBlock s t 0x4548 (gpr s 13 + (gpr s 3 <<< (2 : Nat)) + 0x0) (dword s 15) := by
  refine putBlock (n := 32) h 0x4548 w (dword s 15)
    (mov_m32_r32_effect_step_data 0x100004543 0x45 (by decide) 7 (.sib 13 (some 3) 2 (.d8 0x0)) (by decide) (by decide) (by decide))
    (mov_m32_r32_effect_exact_data 0x100004543 0x45 (by decide) 7 (.sib 13 (some 3) 2 (.d8 0x0)) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM32R32Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM32R32Effect]) rfl)

theorem x4548 [DataModel σ] (h : Cursor unpackCode origin s 0x4548) (rd : DataReadable s (gpr s 5 + (-48#64)) 8) :
    ∃ t, Cursor unpackCode origin t 0x454c ∧
      gpr t = setReg (gpr s) 12 (memLoad s.external (gpr s 5 + (-48#64)) 64) := by
  obtain ⟨t,go,e⟩ := exec h 0x454c
    (mov_r64_m64_effect_step_data 0x100004548 0x4c (by decide) 4 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x100004548 0x4c (by decide) 4 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 12) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 12,.rip]; simp; exact ne) rfl

theorem x454c (h : Cursor unpackCode origin s 0x454c) :
    ∃ t, Cursor unpackCode origin t 0x4550 ∧
      gpr t = setReg (gpr s) 12 ((dword s 12 ||| BitVec.twoPow 32 (bitOffset (dword s 3))).setWidth 64) := by
  obtain ⟨t,go,e⟩ := exec h 0x4550
    (bts_r32_r32_rex_effect_step 0x10000454c 0x41 (by decide) 0xdc (by decide))
    (bts_r32_r32_rex_effect_exact 0x10000454c 0x41 (by decide) 0xdc (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 12) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 12,.flags,.rip]; simp; exact ne) rfl

theorem x4550 [DataModel σ] [StackModel σ] (h : Cursor unpackCode origin s 0x4550) :
    ∃ t, Cursor unpackCode origin t 0x45b9 ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := exec h 0x45b9
    (jmp_rel8_effect_step_data 0x100004550 0x67 (Nat.lt_of_lt_of_le (by decide) h.wide))
    (jmp_rel8_effect_exact_data 0x100004550 0x67 (Nat.lt_of_lt_of_le (by decide) h.wide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x4552 [DataModel σ] (h : Cursor unpackCode origin s 0x4552) (rd : DataReadable s (gpr s 3 + 0) 4) :
    ∃ t, Cursor unpackCode origin t 0x4555 ∧
      gpr t = gpr s ∧
      cond t 5 = !(memLoad s.external (gpr s 3 + 0) 32 == (0x2 : BitVec 32)) := by
  obtain ⟨t,go,e⟩ := exec h 0x4555
    (cmp_m32_imm8_effect_step_data 0x100004552 (.base 3 .none) (by decide) (by decide) (by decide) 0x2)
    (cmp_m32_imm8_effect_exact_data 0x100004552 (.base 3 .none) (by decide) (by decide) (by decide) 0x2)
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (memLoad s.external (gpr s 3 + 0) 32) ((0x2 : BitVec 32)) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

theorem x4555 [DataModel σ] (h : Cursor unpackCode origin s 0x4555) :
    ∃ t, Cursor unpackCode origin t (if cond s 5 then 0x45d1 else 0x4557) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := exec h (if cond s 5 then 0x45d1 else 0x4557)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100004555)
      (jcc_rel8_effect_step 0x100004555 5 0x7a) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100004555)
      (jcc_rel8_effect_exact 0x100004555 5 0x7a) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0x45d1 else pcAt 0x4557) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x4557 (h : Cursor unpackCode origin s 0x4557) :
    ∃ t, Cursor unpackCode origin t 0x455a ∧
      gpr t = setReg (gpr s) 15 ((dword s 15 + 1).setWidth 64) := by
  obtain ⟨t,go,e⟩ := exec h 0x455a
    (inc_r32_rex_effect_step 0x100004557 0x41 0xc7 (by decide) (by decide) (by decide))
    (inc_r32_rex_effect_exact 0x100004557 0x41 0xc7 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 15) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 15,.flags,.rip]; simp; exact ne) rfl

theorem x455a (h : Cursor unpackCode origin s 0x455a) :
    ∃ t, Cursor unpackCode origin t 0x4561 ∧
      gpr t = setReg (gpr s) 6 (0x1008a7750) ∧ cond t 4 = cond s 4 := by
  obtain ⟨t,go,e⟩ := exec h 0x4561
    (lea_r64_effect_step 0x10000455a 0x48 (by decide) 6 (.rip 0x8a31ef) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x10000455a 0x48 (by decide) 6 (.rip 0x8a31ef) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · refine written (t := t) (s := s) (d := 6) e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl
  · have f : CoreTransfer.status t = CoreTransfer.status s :=
      e.agrees.agree .flags (by change _ ∉ [Component.reg 6,.rip]; decide) rfl
    rw [CoreTransfer.cond,CoreTransfer.cond,f]

theorem x4561 [DataModel σ] (h : Cursor unpackCode origin s 0x4561) (rd : DataReadable s (gpr s 5 + (-64#64)) 8) :
    ∃ t, Cursor unpackCode origin t 0x4565 ∧
      gpr t = setReg (gpr s) 0 (memLoad s.external (gpr s 5 + (-64#64)) 64) := by
  obtain ⟨t,go,e⟩ := exec h 0x4565
    (mov_r64_m64_effect_step_data 0x100004561 0x48 (by decide) 0 (.base 5 (.d8 0xc0)) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x100004561 0x48 (by decide) 0 (.base 5 (.d8 0xc0)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem x4565 [DataModel σ] (h : Cursor unpackCode origin s 0x4565) (rd : DataReadable s (gpr s 6 + (gpr s 0 <<< (2 : Nat)) + 0x4) 4) :
    ∃ t, Cursor unpackCode origin t 0x4569 ∧
      gpr t = setReg (gpr s) 0 ((memLoad s.external (gpr s 6 + (gpr s 0 <<< (2 : Nat)) + 0x4) 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := exec h 0x4569
    (mov_r32_m32_low_effect_step_data 0x100004565 0 (.sib 6 (some 0) 2 (.d8 0x4)) (by decide) (by decide) (by decide))
    (mov_r32_m32_low_effect_exact_data 0x100004565 0 (.sib 6 (some 0) 2 (.d8 0x4)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem x4569 (h : Cursor unpackCode origin s 0x4569) :
    ∃ t, Cursor unpackCode origin t 0x456c ∧
      gpr t = gpr s ∧
      cond t 3 = !decide ((dword s 15).toNat < (dword s 0).toNat) := by
  obtain ⟨t,go,e⟩ := exec h 0x456c
    (cmp_r32_r32_rex_effect_step 0x100004569 0x41 0xc7 (by decide) (by decide))
    (cmp_r32_r32_rex_effect_exact 0x100004569 0x41 0xc7 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 15) (dword s 0) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_3,f,Refine.cmpSpec_CF]

theorem x456c [DataModel σ] (h : Cursor unpackCode origin s 0x456c) :
    ∃ t, Cursor unpackCode origin t (if cond s 3 then 0x45b5 else 0x456e) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := exec h (if cond s 3 then 0x45b5 else 0x456e)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000456c)
      (jcc_rel8_effect_step 0x10000456c 3 0x47) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000456c)
      (jcc_rel8_effect_exact 0x10000456c 3 0x47) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 3 then pcAt 0x45b5 else pcAt 0x456e) = _; cases cond s 3 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x456e [DataModel σ] (h : Cursor unpackCode origin s 0x456e) (rd : DataReadable s (gpr s 5 + (-48#64)) 8) :
    ∃ t, Cursor unpackCode origin t 0x4572 ∧
      gpr t = setReg (gpr s) 12 (memLoad s.external (gpr s 5 + (-48#64)) 64) := by
  obtain ⟨t,go,e⟩ := exec h 0x4572
    (mov_r64_m64_effect_step_data 0x10000456e 0x4c (by decide) 4 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x10000456e 0x4c (by decide) 4 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 12) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 12,.rip]; simp; exact ne) rfl

theorem x4572 (h : Cursor unpackCode origin s 0x4572) :
    ∃ t, Cursor unpackCode origin t 0x4575 ∧
      gpr t = setReg (gpr s) 1 ((dword s 15).setWidth 64) := by
  obtain ⟨t,go,e⟩ := exec h 0x4575
    (mov_r32_r32_rex_effect_step 0x100004572 0x44 0xf9 (by decide) (by decide))
    (mov_r32_r32_rex_effect_exact 0x100004572 0x44 0xf9 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem x4575 (h : Cursor unpackCode origin s 0x4575) :
    ∃ t, Cursor unpackCode origin t 0x4579 ∧
      gpr t = setReg (gpr s) 2 ((gpr s 1 + (gpr s 1 <<< (2 : Nat)) + 0)) := by
  obtain ⟨t,go,e⟩ := exec h 0x4579
    (lea_r64_effect_step 0x100004575 0x48 (by decide) 2 (.sib 1 (some 1) 2 .none) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100004575 0x48 (by decide) 2 (.sib 1 (some 1) 2 .none) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem x4579 [DataModel σ] (h : Cursor unpackCode origin s 0x4579) (rd : DataReadable s (gpr s 6 + (gpr s 2 <<< (2 : Nat)) + 0) 4) :
    ∃ t, Cursor unpackCode origin t 0x457c ∧
      gpr t = setReg (gpr s) 1 ((memLoad s.external (gpr s 6 + (gpr s 2 <<< (2 : Nat)) + 0) 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := exec h 0x457c
    (mov_r32_m32_low_effect_step_data 0x100004579 1 (.sib 6 (some 2) 2 .none) (by decide) (by decide) (by decide))
    (mov_r32_m32_low_effect_exact_data 0x100004579 1 (.sib 6 (some 2) 2 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem x457c (h : Cursor unpackCode origin s 0x457c) :
    ∃ t, Cursor unpackCode origin t 0x457f ∧
      gpr t = gpr s ∧
      cond t 5 = !(dword s 1 == (0x1 : BitVec 32)) := by
  obtain ⟨t,go,e⟩ := exec h 0x457f
    (cmp_r32_imm8_effect_step 0x10000457c 0xf9 0x1 (by decide) (by decide))
    (cmp_r32_imm8_effect_exact 0x10000457c 0xf9 0x1 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 1) ((0x1 : BitVec 32)) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

theorem x457f [DataModel σ] (h : Cursor unpackCode origin s 0x457f) :
    ∃ t, Cursor unpackCode origin t (if cond s 5 then 0x458b else 0x4581) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := exec h (if cond s 5 then 0x458b else 0x4581)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000457f)
      (jcc_rel8_effect_step 0x10000457f 5 0xa) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000457f)
      (jcc_rel8_effect_exact 0x10000457f 5 0xa) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0x458b else pcAt 0x4581) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x4581 [DataModel σ] (h : Cursor unpackCode origin s 0x4581) (rd : DataReadable s (gpr s 6 + (gpr s 2 <<< (2 : Nat)) + 0x4) 4) :
    ∃ t, Cursor unpackCode origin t 0x4586 ∧
      gpr t = setReg (gpr s) 15 ((memLoad s.external (gpr s 6 + (gpr s 2 <<< (2 : Nat)) + 0x4) 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := exec h 0x4586
    (mov_r32_m32_effect_step_data 0x100004581 0x44 (by decide) 7 (.sib 6 (some 2) 2 (.d8 0x4)) (by decide) (by decide) (by decide))
    (mov_r32_m32_effect_exact_data 0x100004581 0x44 (by decide) 7 (.sib 6 (some 2) 2 (.d8 0x4)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 15) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 15,.rip]; simp; exact ne) rfl

theorem x4586 (h : Cursor unpackCode origin s 0x4586) :
    ∃ t, Cursor unpackCode origin t 0x4589 ∧
      gpr t = gpr s ∧
      cond t 2 = decide ((dword s 15).toNat < (dword s 0).toNat) := by
  obtain ⟨t,go,e⟩ := exec h 0x4589
    (cmp_r32_r32_rex_effect_step 0x100004586 0x41 0xc7 (by decide) (by decide))
    (cmp_r32_r32_rex_effect_exact 0x100004586 0x41 0xc7 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 15) (dword s 0) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_2,f,Refine.cmpSpec_CF]

theorem x4589 [DataModel σ] (h : Cursor unpackCode origin s 0x4589) :
    ∃ t, Cursor unpackCode origin t (if cond s 2 then 0x4572 else 0x458b) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := exec h (if cond s 2 then 0x4572 else 0x458b)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100004589)
      (jcc_rel8_effect_step 0x100004589 2 0xe7) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100004589)
      (jcc_rel8_effect_exact 0x100004589 2 0xe7) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 2 then pcAt 0x4572 else pcAt 0x458b) = _; cases cond s 2 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x458b (h : Cursor unpackCode origin s 0x458b) :
    ∃ t, Cursor unpackCode origin t 0x458d ∧
      gpr t = setReg (gpr s) 0 ((dword s 0 ^^^ dword s 0).setWidth 64) := by
  obtain ⟨t,go,e⟩ := exec h 0x458d
    (xor_r32_r32_effect_step 0x10000458b 0xc0 (by decide))
    (xor_r32_r32_effect_exact 0x10000458b 0xc0 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem x458d (h : Cursor unpackCode origin s 0x458d) :
    ∃ t, Cursor unpackCode origin t 0x4590 ∧
      gpr t = gpr s ∧
      cond t 4 = (dword s 1 == (0x1 : BitVec 32)) := by
  obtain ⟨t,go,e⟩ := exec h 0x4590
    (cmp_r32_imm8_effect_step 0x10000458d 0xf9 0x1 (by decide) (by decide))
    (cmp_r32_imm8_effect_exact 0x10000458d 0xf9 0x1 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 1) ((0x1 : BitVec 32)) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF]

theorem x4590 (h : Cursor unpackCode origin s 0x4590) :
    ∃ t, Cursor unpackCode origin t 0x4593 ∧
      gpr t = setReg (gpr s) 0 (mergeGPR 8 (if cond s 4 then 1 else 0) (gpr s 0)) := by
  obtain ⟨t,go,e⟩ := exec h 0x4593
    (X86Proofs.Lift.StepEffect.atFlags fun c => (setcc_r8_effect_step 0x100004590 4 0xc0 (by decide) (by decide) c))
    (X86Proofs.Lift.StepExact.atFlags fun c => (setcc_r8_effect_exact 0x100004590 4 0xc0 (by decide) (by decide) c))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem x4593 [DataModel σ] [StackModel σ] (h : Cursor unpackCode origin s 0x4593) :
    ∃ t, Cursor unpackCode origin t 0x45af ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := exec h 0x45af
    (jmp_rel8_effect_step_data 0x100004593 0x1a (Nat.lt_of_lt_of_le (by decide) h.wide))
    (jmp_rel8_effect_exact_data 0x100004593 0x1a (Nat.lt_of_lt_of_le (by decide) h.wide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x4595 [DataModel σ] (h : Cursor unpackCode origin s 0x4595) (rd : DataReadable s (gpr s 15 + (gpr s 12 <<< (0 : Nat)) + 0x18) 4) :
    ∃ t, Cursor unpackCode origin t 0x459a ∧
      gpr t = setReg (gpr s) 1 ((memLoad s.external (gpr s 15 + (gpr s 12 <<< (0 : Nat)) + 0x18) 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := exec h 0x459a
    (mov_r32_m32_effect_step_data 0x100004595 0x43 (by decide) 1 (.sib 15 (some 12) 0 (.d8 0x18)) (by decide) (by decide) (by decide))
    (mov_r32_m32_effect_exact_data 0x100004595 0x43 (by decide) 1 (.sib 15 (some 12) 0 (.d8 0x18)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem x459a [DataModel σ] (h : Cursor unpackCode origin s 0x459a) (rd : DataReadable s (gpr s 3 + 0) 4) :
    ∃ t, Cursor unpackCode origin t 0x459c ∧
      gpr t = setReg (gpr s) 2 ((memLoad s.external (gpr s 3 + 0) 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := exec h 0x459c
    (mov_r32_m32_low_effect_step_data 0x10000459a 2 (.base 3 .none) (by decide) (by decide) (by decide))
    (mov_r32_m32_low_effect_exact_data 0x10000459a 2 (.base 3 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem x459c (h : Cursor unpackCode origin s 0x459c) :
    ∃ t, Cursor unpackCode origin t 0x459e ∧
      gpr t = setReg (gpr s) 0 ((dword s 0 ^^^ dword s 0).setWidth 64) := by
  obtain ⟨t,go,e⟩ := exec h 0x459e
    (xor_r32_r32_effect_step 0x10000459c 0xc0 (by decide))
    (xor_r32_r32_effect_exact 0x10000459c 0xc0 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem x459e (h : Cursor unpackCode origin s 0x459e) :
    ∃ t, Cursor unpackCode origin t 0x45a1 ∧
      gpr t = gpr s ∧
      cond t 2 = (dword s 1).getLsbD (bitOffset (dword s 2)) := by
  obtain ⟨t,go,e⟩ := exec h 0x45a1
    (bt_r32_r32_effect_step 0x10000459e 0xd1 (by decide))
    (bt_r32_r32_effect_exact 0x10000459e 0xd1 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · rw [CoreTransfer.cond,condHolds_2]
    exact e.flags.1

theorem x45a1 (h : Cursor unpackCode origin s 0x45a1) :
    ∃ t, Cursor unpackCode origin t 0x45a4 ∧
      gpr t = setReg (gpr s) 0 (mergeGPR 8 (if cond s 2 then 1 else 0) (gpr s 0)) := by
  obtain ⟨t,go,e⟩ := exec h 0x45a4
    (X86Proofs.Lift.StepEffect.atFlags fun c => (setcc_r8_effect_step 0x1000045a1 2 0xc0 (by decide) (by decide) c))
    (X86Proofs.Lift.StepExact.atFlags fun c => (setcc_r8_effect_exact 0x1000045a1 2 0xc0 (by decide) (by decide) c))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem x45a4 [DataModel σ] (h : Cursor unpackCode origin s 0x45a4) (rd : DataReadable s (gpr s 5 + (-48#64)) 8) :
    ∃ t, Cursor unpackCode origin t 0x45a8 ∧
      gpr t = setReg (gpr s) 12 (memLoad s.external (gpr s 5 + (-48#64)) 64) := by
  obtain ⟨t,go,e⟩ := exec h 0x45a8
    (mov_r64_m64_effect_step_data 0x1000045a4 0x4c (by decide) 4 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x1000045a4 0x4c (by decide) 4 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 12) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 12,.rip]; simp; exact ne) rfl

theorem x45a8 (h : Cursor unpackCode origin s 0x45a8) :
    ∃ t, Cursor unpackCode origin t 0x45af ∧
      gpr t = setReg (gpr s) 6 (0x1008a7750) := by
  obtain ⟨t,go,e⟩ := exec h 0x45af
    (lea_r64_effect_step 0x1000045a8 0x48 (by decide) 6 (.rip 0x8a31a1) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x1000045a8 0x48 (by decide) 6 (.rip 0x8a31a1) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem x45af (h : Cursor unpackCode origin s 0x45af) :
    ∃ t, Cursor unpackCode origin t 0x45b1 ∧
      gpr t = gpr s ∧
      cond t 5 = !(dword s 0 == 0) := by
  obtain ⟨t,go,e⟩ := exec h 0x45b1
    (test_r32_r32_effect_step 0x1000045af 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x1000045af 0xc0 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((dword s 0 &&& dword s 0) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_5,f,BitVec.and_self]

theorem x45b1 [DataModel σ] (h : Cursor unpackCode origin s 0x45b1) :
    ∃ t, Cursor unpackCode origin t (if cond s 5 then 0x45b9 else 0x45b3) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := exec h (if cond s 5 then 0x45b9 else 0x45b3)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000045b1)
      (jcc_rel8_effect_step 0x1000045b1 5 0x6) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000045b1)
      (jcc_rel8_effect_exact 0x1000045b1 5 0x6) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0x45b9 else pcAt 0x45b3) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x45b3 [DataModel σ] [StackModel σ] (h : Cursor unpackCode origin s 0x45b3) :
    ∃ t, Cursor unpackCode origin t 0x45d1 ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := exec h 0x45d1
    (jmp_rel8_effect_step_data 0x1000045b3 0x1c (Nat.lt_of_lt_of_le (by decide) h.wide))
    (jmp_rel8_effect_exact_data 0x1000045b3 0x1c (Nat.lt_of_lt_of_le (by decide) h.wide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x45b5 [DataModel σ] (h : Cursor unpackCode origin s 0x45b5) (rd : DataReadable s (gpr s 5 + (-48#64)) 8) :
    ∃ t, Cursor unpackCode origin t 0x45b9 ∧
      gpr t = setReg (gpr s) 12 (memLoad s.external (gpr s 5 + (-48#64)) 64) := by
  obtain ⟨t,go,e⟩ := exec h 0x45b9
    (mov_r64_m64_effect_step_data 0x1000045b5 0x4c (by decide) 4 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x1000045b5 0x4c (by decide) 4 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 12) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 12,.rip]; simp; exact ne) rfl

theorem x45b9 [DataModel σ] (h : Cursor unpackCode origin s 0x45b9) (rd : DataReadable s (gpr s 5 + (-64#64)) 8) :
    ∃ t, Cursor unpackCode origin t 0x45bd ∧
      gpr t = setReg (gpr s) 0 (memLoad s.external (gpr s 5 + (-64#64)) 64) := by
  obtain ⟨t,go,e⟩ := exec h 0x45bd
    (mov_r64_m64_effect_step_data 0x1000045b9 0x48 (by decide) 0 (.base 5 (.d8 0xc0)) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x1000045b9 0x48 (by decide) 0 (.base 5 (.d8 0xc0)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem x45bd [DataModel σ] (h : Cursor unpackCode origin s 0x45bd) (rd : DataReadable s (gpr s 6 + (gpr s 0 <<< (2 : Nat)) + 0x4) 4) :
    ∃ t, Cursor unpackCode origin t 0x45c2 ∧
      gpr t = setReg (gpr s) 15 ((memLoad s.external (gpr s 6 + (gpr s 0 <<< (2 : Nat)) + 0x4) 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := exec h 0x45c2
    (mov_r32_m32_effect_step_data 0x1000045bd 0x44 (by decide) 7 (.sib 6 (some 0) 2 (.d8 0x4)) (by decide) (by decide) (by decide))
    (mov_r32_m32_effect_exact_data 0x1000045bd 0x44 (by decide) 7 (.sib 6 (some 0) 2 (.d8 0x4)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 15) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 15,.rip]; simp; exact ne) rfl

theorem x45c2 [DataModel σ] (h : Cursor unpackCode origin s 0x45c2) (rd : DataReadable s (gpr s 5 + (-80#64)) 8) :
    ∃ t, Cursor unpackCode origin t 0x45c6 ∧
      gpr t = setReg (gpr s) 0 (memLoad s.external (gpr s 5 + (-80#64)) 64) := by
  obtain ⟨t,go,e⟩ := exec h 0x45c6
    (mov_r64_m64_effect_step_data 0x1000045c2 0x48 (by decide) 0 (.base 5 (.d8 0xb0)) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x1000045c2 0x48 (by decide) 0 (.base 5 (.d8 0xb0)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem x45c6 [DataModel σ] (h : Cursor unpackCode origin s 0x45c6) (rd : DataReadable s (gpr s 0 + 0) 4) :
    ∃ t, Cursor unpackCode origin t 0x45c9 ∧
      gpr t = gpr s ∧
      cond t 2 = decide ((dword s 15).toNat < (memLoad s.external (gpr s 0 + 0) 32).toNat) := by
  obtain ⟨t,go,e⟩ := exec h 0x45c9
    (cmp_r32_m32_rex_effect_step_data 0x1000045c6 0x44 (by decide) 7 (.base 0 .none) (by decide) (by decide) (by decide))
    (cmp_r32_m32_rex_effect_exact_data 0x1000045c6 0x44 (by decide) 7 (.base 0 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 15) (memLoad s.external (gpr s 0 + 0) 32) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_2,f,Refine.cmpSpec_CF]

theorem x45c9 [DataModel σ] (h : Cursor unpackCode origin s 0x45c9) :
    ∃ t, Cursor unpackCode origin t (if cond s 2 then 0x4473 else 0x45cf) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := exec h (if cond s 2 then 0x4473 else 0x45cf)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000045c9)
      (jcc_rel32_effect_step 0x1000045c9 2 0xfffffea4) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000045c9)
      (jcc_rel32_effect_exact 0x1000045c9 2 0xfffffea4) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 2 then pcAt 0x4473 else pcAt 0x45cf) = _; cases cond s 2 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x45cf [DataModel σ] [StackModel σ] (h : Cursor unpackCode origin s 0x45cf) :
    ∃ t, Cursor unpackCode origin t 0x45d4 ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := exec h 0x45d4
    (jmp_rel8_effect_step_data 0x1000045cf 0x3 (Nat.lt_of_lt_of_le (by decide) h.wide))
    (jmp_rel8_effect_exact_data 0x1000045cf 0x3 (Nat.lt_of_lt_of_le (by decide) h.wide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x45d1 (h : Cursor unpackCode origin s 0x45d1) :
    ∃ t, Cursor unpackCode origin t 0x45d4 ∧
      gpr t = setReg (gpr s) 12 ((dword s 12 ^^^ dword s 12).setWidth 64) := by
  obtain ⟨t,go,e⟩ := exec h 0x45d4
    (xor_r32_r32_rex_effect_step 0x1000045d1 0x45 0xe4 (by decide) (by decide))
    (xor_r32_r32_rex_effect_exact 0x1000045d1 0x45 0xe4 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 12) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 12,.flags,.rip]; simp; exact ne) rfl

theorem x45d4 (h : Cursor unpackCode origin s 0x45d4) :
    ∃ t, Cursor unpackCode origin t 0x45d7 ∧
      gpr t = setReg (gpr s) 0 ((dword s 12).setWidth 64) := by
  obtain ⟨t,go,e⟩ := exec h 0x45d7
    (mov_r32_r32_rex_effect_step 0x1000045d4 0x44 0xe0 (by decide) (by decide))
    (mov_r32_r32_rex_effect_exact 0x1000045d4 0x44 0xe0 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem x45d7 (h : Cursor unpackCode origin s 0x45d7) :
    ∃ t, Cursor unpackCode origin t 0x45db ∧
      gpr t = setReg (gpr s) 4 (gpr s 4 + 0x28) := by
  obtain ⟨t,go,e⟩ := exec h 0x45db
    (add_r64_imm8_effect_step 0x1000045d7 0x48 0xc4 0x28 (by decide) (by decide) (by decide))
    (add_r64_imm8_effect_exact 0x1000045d7 0x48 0xc4 0x28 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 4) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 4,.flags,.rip]; simp; exact ne) rfl

open ToolsArgs (ReturnLayout SavedLayout Saving slotSP savedIndex)
variable {after : σ} {verdict : Word} [DataModel σ]

theorem unpackSave [StackModel σ] (layout : SavedLayout unpackCode s) (start : Binary.Site unpackCode s 0x43fb) :
    ∃ t, Saving unpackCode s t 0x4408 6 ∧ gpr t 5 = slotSP s 1 := by
  have p : Saving unpackCode s s 0x43fb 0 := ⟨start,.nil _,rfl,rfl,fun _ _ _ => rfl⟩
  obtain ⟨a,pa,_⟩ := Saving.pushSlot layout p (by decide) rfl 0x43fc 1
    (push_r64_effect_step_data 0x1000043fb 0x55 (by decide))
    (push_r64_effect_exact_data 0x1000043fb 0x55 (by decide)) rfl rfl rfl
  obtain ⟨b,pb,gb⟩ := x43fc pa.toSite.start
  have p1 := pa.setBP pb gb
  obtain ⟨t2,p2,bp2⟩ := Saving.pushSlot layout p1 (by decide)
    (p1.keep _ (by decide) (by decide)) 0x4401 2
    (push_r64_rex_effect_step_data 0x1000043ff 0x41 0x57 (by decide) (by decide))
    (push_r64_rex_effect_exact_data 0x1000043ff 0x41 0x57 (by decide) (by decide)) rfl rfl rfl
  obtain ⟨t3,p3,bp3⟩ := Saving.pushSlot layout p2 (by decide)
    (p2.keep _ (by decide) (by decide)) 0x4403 2
    (push_r64_rex_effect_step_data 0x100004401 0x41 0x56 (by decide) (by decide))
    (push_r64_rex_effect_exact_data 0x100004401 0x41 0x56 (by decide) (by decide)) rfl rfl rfl
  obtain ⟨t4,p4,bp4⟩ := Saving.pushSlot layout p3 (by decide)
    (p3.keep _ (by decide) (by decide)) 0x4405 2
    (push_r64_rex_effect_step_data 0x100004403 0x41 0x55 (by decide) (by decide))
    (push_r64_rex_effect_exact_data 0x100004403 0x41 0x55 (by decide) (by decide)) rfl rfl rfl
  obtain ⟨t5,p5,bp5⟩ := Saving.pushSlot layout p4 (by decide)
    (p4.keep _ (by decide) (by decide)) 0x4407 2
    (push_r64_rex_effect_step_data 0x100004405 0x41 0x54 (by decide) (by decide))
    (push_r64_rex_effect_exact_data 0x100004405 0x41 0x54 (by decide) (by decide)) rfl rfl rfl
  obtain ⟨t6,p6,bp6⟩ := Saving.pushSlot layout p5 (by decide)
    (p5.keep _ (by decide) (by decide)) 0x4408 1
    (push_r64_effect_step_data 0x100004407 0x53 (by decide))
    (push_r64_effect_exact_data 0x100004407 0x53 (by decide)) rfl rfl rfl
  refine ⟨t6,p6,?_⟩
  rw [bp6,bp5,bp4,bp3,bp2,gb]; exact pa.sp

theorem unpackRestore [StackModel σ] (layout : ReturnLayout s after)
    (p6 : Exiting unpackCode s t 0x45db 6 after verdict) : ∃ u, Back s u after verdict := by
  obtain ⟨t5,p5⟩ := Exiting.popSlot layout p6 (by decide) 0x45dc 1
    (pop_r64_effect_step_data 0x1000045db 0x5b (by decide) (by decide))
    (pop_r64_effect_exact_data 0x1000045db 0x5b (by decide)) rfl rfl rfl
  obtain ⟨t4,p4⟩ := Exiting.popSlot layout p5 (by decide) 0x45de 2
    (pop_r64_rex_effect_step_data 0x1000045dc 0x41 0x5c (by decide) (by decide) (by decide))
    (pop_r64_rex_effect_exact_data 0x1000045dc 0x41 0x5c (by decide) (by decide)) rfl rfl rfl
  obtain ⟨t3,p3⟩ := Exiting.popSlot layout p4 (by decide) 0x45e0 2
    (pop_r64_rex_effect_step_data 0x1000045de 0x41 0x5d (by decide) (by decide) (by decide))
    (pop_r64_rex_effect_exact_data 0x1000045de 0x41 0x5d (by decide) (by decide)) rfl rfl rfl
  obtain ⟨t2,p2⟩ := Exiting.popSlot layout p3 (by decide) 0x45e2 2
    (pop_r64_rex_effect_step_data 0x1000045e0 0x41 0x5e (by decide) (by decide) (by decide))
    (pop_r64_rex_effect_exact_data 0x1000045e0 0x41 0x5e (by decide) (by decide)) rfl rfl rfl
  obtain ⟨t1,p1⟩ := Exiting.popSlot layout p2 (by decide) 0x45e4 2
    (pop_r64_rex_effect_step_data 0x1000045e2 0x41 0x5f (by decide) (by decide) (by decide))
    (pop_r64_rex_effect_exact_data 0x1000045e2 0x41 0x5f (by decide) (by decide)) rfl rfl rfl
  obtain ⟨t0,p0⟩ := Exiting.popSlot layout p1 (by decide) 0x45e5 1
    (pop_r64_effect_step_data 0x1000045e4 0x5d (by decide) (by decide))
    (pop_r64_effect_exact_data 0x1000045e4 0x5d (by decide)) rfl rfl rfl
  exact Exiting.leave layout p0 rfl rfl

end JobChannel.HTTPS.Agent.ServiceElf.Decode
