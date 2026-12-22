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

def itemCode : Region := ⟨0x39a2, [
    0x48,0x89,0x45,0xb8,0x81,0x7d,0xb8,0x80,0x00,0x00,0x00,0x0f,0x84,0xf6,0x05,0x00,
    0x00,0x8b,0x7d,0xd0,0x48,0x8d,0xb5,0x20,0xff,0xff,0xff,0xe8,0x39,0x0a,0x00,0x00,
    0x85,0xc0,0x0f,0x84,0xdf,0x05,0x00,0x00,0x41,0x89,0xc5,0x8b,0x85,0x20,0xff,0xff,
    0xff,0x48,0x85,0xc0,0x74,0x32,0x48,0x8d,0x04,0x80,0x41,0x83,0x3c,0x84,0x03,0x0f,
    0x85,0xc2,0x05,0x00,0x00,0x41,0x8b,0x7c,0x84,0x0c,0x48,0x8d,0x05,0x7d,0x3d,0x9e,
    0x00,0x48,0x01,0xc7,0x48,0x8d,0x35,0x0f,0x36,0x02,0x00,0xe8,0xde,0xc6,0xff,0xff,
    0x85,0xc0,0x0f,0x85,0x9f,0x05,0x00,0x00,0x8b,0xbd,0x34,0xff,0xff,0xff,0xe8,0xd1,
    0x0b,0x00,0x00,0x85,0xc0,0x0f,0x84,0x8c,0x05,0x00,0x00,0x8b,0x85,0x44,0xff,0xff,
    0xff,0x48,0x8d,0x04,0x80,0x41,0x83,0x3c,0x84,0x03,0x0f,0x85,0x77,0x05,0x00,0x00,
    0x45,0x89,0xee,0x41,0x81,0xe6,0xde,0xfd,0xff,0xff,0x41,0x8b,0x7c,0x84,0x0c,0x48,
    0x8d,0x05,0x28,0x3d,0x9e,0x00,0x48,0x01,0xc7,0x48,0x8d,0x35,0x26,0x3d,0x02,0x00,
    0xe8,0x89,0xc6,0xff,0xff,0x85,0xc0,0x0f,0x84,0xc7,0x00,0x00,0x00,0x8b,0x85,0x44,
    0xff,0xff,0xff,0x48,0x8d,0x04,0x80,0x41,0x83,0x3c,0x84,0x03,0x0f,0x85,0x35,0x05,
    0x00,0x00,0x41,0x8b,0x7c,0x84,0x0c,0x48,0x8d,0x05,0xf0,0x3c,0x9e,0x00,0x48,0x01,
    0xc7,0x48,0x8d,0x35,0xa5,0x3a,0x02,0x00,0xe8,0x51,0xc6,0xff,0xff,0x85,0xc0,0x0f,
    0x84,0xfa,0x02,0x00,0x00,0x8b,0x85,0x44,0xff,0xff,0xff,0x48,0x8d,0x04,0x80,0x41,
    0x83,0x3c,0x84,0x03,0x0f,0x85,0xfd,0x04,0x00,0x00,0x41,0x8b,0x7c,0x84,0x0c,0x48,
    0x8d,0x05,0xb8,0x3c,0x9e,0x00,0x48,0x01,0xc7,0x48,0x8d,0x35,0xd0,0x38,0x02,0x00,
    0xe8,0x19,0xc6,0xff,0xff,0x41,0x81,0xe5,0xde,0xc5,0xff,0xff,0x41,0x09,0xc5,0x0f,
    0x85,0xd2,0x04,0x00,0x00,0x8b,0xbd,0x50,0xff,0xff,0xff,0x48,0x8d,0x35,0xa2,0x3c,
    0x02,0x00,0x31,0xd2,0xe8,0x41,0x0c,0x00,0x00,0x85,0xc0,0x0f,0x84,0xb6,0x04,0x00,
    0x00,0x8b,0xbd,0x4c,0xff,0xff,0xff,0x48,0x8d,0x35,0x8f,0x3d,0x02,0x00,0x31,0xd2,
    0xe8,0x25,0x0c,0x00,0x00,0x85,0xc0,0x0f,0x84,0x9a,0x04,0x00,0x00,0x8b,0xbd,0x54,
    0xff,0xff,0xff,0xbe,0x00,0x00,0x10,0x00,0x31,0xd2,0xe8,0xbd,0x0b,0x00,0x00,0xe9,
    0x10,0x03,0x00,0x00]⟩

theorem itemFound : itemCode.found image := sectionAt (by decide +kernel)

variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u origin : X86.State σ}

theorem x3ad7 [DataModel σ] (h : Cursor itemCode origin s 0x3ad7) (rd : DataReadable s (gpr s 5 + (-176#64)) 4) :
    ∃ t, Cursor itemCode origin t 0x3add ∧
      gpr t = setReg (gpr s) 7 ((memLoad s.external (gpr s 5 + (-176#64)) 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := exec h 0x3add
    (mov_r32_m32_low_effect_step_data 0x100003ad7 7 (.base 5 (.d32 0xffffff50)) (by decide) (by decide) (by decide))
    (mov_r32_m32_low_effect_exact_data 0x100003ad7 7 (.base 5 (.d32 0xffffff50)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem x3add (h : Cursor itemCode origin s 0x3add) :
    ∃ t, Cursor itemCode origin t 0x3ae4 ∧
      gpr t = setReg (gpr s) 6 (0x100027786) := by
  obtain ⟨t,go,e⟩ := exec h 0x3ae4
    (lea_r64_effect_step 0x100003add 0x48 (by decide) 6 (.rip 0x23ca2) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100003add 0x48 (by decide) 6 (.rip 0x23ca2) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem x3ae4 (h : Cursor itemCode origin s 0x3ae4) :
    ∃ t, Cursor itemCode origin t 0x3ae6 ∧
      gpr t = setReg (gpr s) 2 ((dword s 2 ^^^ dword s 2).setWidth 64) := by
  obtain ⟨t,go,e⟩ := exec h 0x3ae6
    (xor_r32_r32_effect_step 0x100003ae4 0xd2 (by decide))
    (xor_r32_r32_effect_exact 0x100003ae4 0xd2 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.flags,.rip]; simp; exact ne) rfl

theorem x3ae6 [DataModel σ] [StackModel σ] (h : Binary.Site itemCode s 0x3ae6)
    (w : DataWritable s (pushAddr s) 8) : ∃ t, Pushed s t 0x472c (pcAt 0x3aeb) :=
  h.direct w 0x472c 0x3aeb 0xc41 rfl rfl rfl rfl (by decide)

theorem x3aeb (h : Cursor itemCode origin s 0x3aeb) :
    ∃ t, Cursor itemCode origin t 0x3aed ∧
      gpr t = gpr s ∧
      cond t 4 = (dword s 0 == 0) := by
  obtain ⟨t,go,e⟩ := exec h 0x3aed
    (test_r32_r32_effect_step 0x100003aeb 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x100003aeb 0xc0 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((dword s 0 &&& dword s 0) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,f,BitVec.and_self]

theorem x3aed [DataModel σ] (h : Cursor itemCode origin s 0x3aed) :
    ∃ t, Cursor itemCode origin t (if cond s 4 then 0x3fa9 else 0x3af3) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := exec h (if cond s 4 then 0x3fa9 else 0x3af3)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100003aed)
      (jcc_rel32_effect_step 0x100003aed 4 0x4b6) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100003aed)
      (jcc_rel32_effect_exact 0x100003aed 4 0x4b6) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x3fa9 else pcAt 0x3af3) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x3af3 [DataModel σ] (h : Cursor itemCode origin s 0x3af3) (rd : DataReadable s (gpr s 5 + (-180#64)) 4) :
    ∃ t, Cursor itemCode origin t 0x3af9 ∧
      gpr t = setReg (gpr s) 7 ((memLoad s.external (gpr s 5 + (-180#64)) 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := exec h 0x3af9
    (mov_r32_m32_low_effect_step_data 0x100003af3 7 (.base 5 (.d32 0xffffff4c)) (by decide) (by decide) (by decide))
    (mov_r32_m32_low_effect_exact_data 0x100003af3 7 (.base 5 (.d32 0xffffff4c)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem x3af9 (h : Cursor itemCode origin s 0x3af9) :
    ∃ t, Cursor itemCode origin t 0x3b00 ∧
      gpr t = setReg (gpr s) 6 (0x10002788f) := by
  obtain ⟨t,go,e⟩ := exec h 0x3b00
    (lea_r64_effect_step 0x100003af9 0x48 (by decide) 6 (.rip 0x23d8f) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100003af9 0x48 (by decide) 6 (.rip 0x23d8f) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem x3b00 (h : Cursor itemCode origin s 0x3b00) :
    ∃ t, Cursor itemCode origin t 0x3b02 ∧
      gpr t = setReg (gpr s) 2 ((dword s 2 ^^^ dword s 2).setWidth 64) := by
  obtain ⟨t,go,e⟩ := exec h 0x3b02
    (xor_r32_r32_effect_step 0x100003b00 0xd2 (by decide))
    (xor_r32_r32_effect_exact 0x100003b00 0xd2 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.flags,.rip]; simp; exact ne) rfl

theorem x3b02 [DataModel σ] [StackModel σ] (h : Binary.Site itemCode s 0x3b02)
    (w : DataWritable s (pushAddr s) 8) : ∃ t, Pushed s t 0x472c (pcAt 0x3b07) :=
  h.direct w 0x472c 0x3b07 0xc25 rfl rfl rfl rfl (by decide)

theorem x3b07 (h : Cursor itemCode origin s 0x3b07) :
    ∃ t, Cursor itemCode origin t 0x3b09 ∧
      gpr t = gpr s ∧
      cond t 4 = (dword s 0 == 0) := by
  obtain ⟨t,go,e⟩ := exec h 0x3b09
    (test_r32_r32_effect_step 0x100003b07 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x100003b07 0xc0 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((dword s 0 &&& dword s 0) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,f,BitVec.and_self]

theorem x3b09 [DataModel σ] (h : Cursor itemCode origin s 0x3b09) :
    ∃ t, Cursor itemCode origin t (if cond s 4 then 0x3fa9 else 0x3b0f) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := exec h (if cond s 4 then 0x3fa9 else 0x3b0f)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100003b09)
      (jcc_rel32_effect_step 0x100003b09 4 0x49a) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100003b09)
      (jcc_rel32_effect_exact 0x100003b09 4 0x49a) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x3fa9 else pcAt 0x3b0f) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

end JobChannel.HTTPS.Agent.ServiceElf.Decode
