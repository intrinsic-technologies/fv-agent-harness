import Harness.Proofs.Guarantees.WorkListSpec

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

namespace Harness.Proofs.ProcessWorkspace.WorkList

open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open JobChannel.HTTPS.Agent
open ToolsEffects (body19ce)

open ToolsShared

variable {s origin : CPU}

private theorem pc1a2f (h : ToolsTrace.Cursor body19ce origin s 0x1a2f) :
    ∃ t, ToolsTrace.Cursor body19ce origin t 0x1a36 ∧
      gpr t = setReg (gpr s) 7 0x10002c0d0 := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1a36
    (lea_r64_effect_step 0x100001a2f 0x48 (by decide) 7 (.rip 0x2a69a) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100001a2f 0x48 (by decide) 7 (.rip 0x2a69a) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 7) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl)⟩

private theorem pc1a36 (h : ToolsTrace.Cursor body19ce origin s 0x1a36) :
    ∃ t, ToolsTrace.Cursor body19ce origin t 0x1a39 ∧
      gpr t = setReg (gpr s) 15 ((dword s 15 ^^^ dword s 15).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1a39
    (xor_r32_r32_rex_effect_step 0x100001a36 0x45 0xff (by decide) (by decide))
    (xor_r32_r32_rex_effect_exact 0x100001a36 0x45 0xff (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 15) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 15,.flags,.rip]; simp; exact ne) rfl)⟩

private theorem pc1a39 (h : ToolsTrace.Cursor body19ce origin s 0x1a39) :
    ∃ t, ToolsTrace.Cursor body19ce origin t 0x1a3e ∧
      gpr t = setReg (gpr s) 0 4 := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1a3e
    (mov_r32_imm32_effect_step 0x100001a39 0xb8 (by decide) 0x4)
    (mov_r32_imm32_effect_exact 0x100001a39 0xb8 (by decide) 0x4)
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 0) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)⟩

private theorem pc1a3e (h : ToolsTrace.Cursor body19ce origin s 0x1a3e) :
    ∃ t, ToolsTrace.Cursor body19ce origin t 0x1a40 ∧
      gpr t = setReg (gpr s) 6 ((dword s 6 ^^^ dword s 6).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1a40
    (xor_r32_r32_effect_step 0x100001a3e 0xf6 (by decide))
    (xor_r32_r32_effect_exact 0x100001a3e 0xf6 (by decide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 6) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.flags,.rip]; simp; exact ne) rfl)⟩

private theorem pc1a40 (h : ToolsTrace.Cursor body19ce origin s 0x1a40) :
    ∃ t, ToolsTrace.Cursor body19ce origin t 0x1a42 ∧
      gpr t = setReg (gpr s) 2 ((dword s 2 ^^^ dword s 2).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1a42
    (xor_r32_r32_effect_step 0x100001a40 0xd2 (by decide))
    (xor_r32_r32_effect_exact 0x100001a40 0xd2 (by decide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 2) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.flags,.rip]; simp; exact ne) rfl)⟩

private theorem pc1a44 (h : ToolsTrace.Cursor body19ce origin s 0x1a44) :
    ∃ t, ToolsTrace.Cursor body19ce origin t 0x1a47 ∧
      gpr t = setReg (gpr s) 14 (gpr s 0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1a47
    (mov_r64_r64_effect_step 0x100001a44 0x49 0xc6 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100001a44 0x49 0xc6 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 14) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 14,.rip]; simp; exact ne) rfl)⟩

private theorem pc1a47 (h : ToolsTrace.Cursor body19ce origin s 0x1a47) :
    ∃ t, ToolsTrace.Cursor body19ce origin t 0x1a4a ∧
      gpr t = gpr s ∧ cond t 8 = (gpr s 0).msb ∧ cond t 4 = (gpr s 0 == 0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1a4a
    (test_r64_r64_effect_step 0x100001a47 0x48 0xc0 (by decide) (by decide))
    (test_r64_r64_effect_exact 0x100001a47 0x48 0xc0 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl,?_⟩
  constructor
  · have z : (JobChannel.CoreTransfer.status t).SF = (gpr s 0 &&& gpr s 0).msb := e.flags.2.2.2.2.1
    rw [JobChannel.CoreTransfer.cond,condHolds_8,z,BitVec.and_self]
  · have z : (JobChannel.CoreTransfer.status t).ZF = ((gpr s 0 &&& gpr s 0) == 0) := e.flags.2.2.2.1
    rw [JobChannel.CoreTransfer.cond,condHolds_4,z,BitVec.and_self]

private theorem pc1a4a (h : ToolsTrace.Cursor body19ce origin s 0x1a4a) :
    ∃ t, ToolsTrace.Cursor body19ce origin t (if cond s 8 then 0x1ec2 else 0x1a50) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 8 then 0x1ec2 else 0x1a50)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001a4a) (jcc_rel32_effect_step 0x100001a4a 8 0x472) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) wide⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001a4a) (jcc_rel32_effect_exact 0x100001a4a 8 0x472) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) wide⟩))
    h.rip rfl rfl rfl (by change (if cond s 8 then pcAt 0x1ec2 else pcAt 0x1a50) = _
                          cases cond s 8 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

private theorem pc1a50 (h : ToolsTrace.Cursor body19ce origin s 0x1a50) :
    ∃ t, ToolsTrace.Cursor body19ce origin t 0x1a55 ∧
      gpr t = setReg (gpr s) 0 1 := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1a55
    (mov_r32_imm32_effect_step 0x100001a50 0xb8 (by decide) 0x1)
    (mov_r32_imm32_effect_exact 0x100001a50 0xb8 (by decide) 0x1)
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 0) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)⟩

private theorem pc1a55 (h : Binary.Site body19ce s 0x1a55) (w : DataWritable s (flag s) 8) :
    ∃ t, ToolsTrace.PutBlock s t 0x1a59 (flag s) (gpr s 0) := by
  refine ToolsTrace.putBlock h 0x1a59 w (gpr s 0)
    (mov_m64_r64_effect_step_data 0x100001a55 0x48 (by decide) 0 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x100001a55 0x48 (by decide) 0 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM64R64Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM64R64Effect]) rfl)

private theorem pc1a59 (h : ToolsTrace.Cursor body19ce origin s 0x1a59) :
    ∃ t, ToolsTrace.Cursor body19ce origin t 0x1a60 ∧
      gpr t = setReg (gpr s) 15 0x100040350 := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1a60
    (lea_r64_effect_step 0x100001a59 0x4c (by decide) 7 (.rip 0x3e8f0) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100001a59 0x4c (by decide) 7 (.rip 0x3e8f0) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 15) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 15,.rip]; simp; exact ne) rfl)⟩

private theorem pc1a60 (h : ToolsTrace.Cursor body19ce origin s 0x1a60) :
    ∃ t, ToolsTrace.Cursor body19ce origin t 0x1a67 ∧
      gpr t = setReg (gpr s) 13 0x10000c000 := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1a67
    (lea_r64_effect_step 0x100001a60 0x4c (by decide) 5 (.rip 0xa599) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100001a60 0x4c (by decide) 5 (.rip 0xa599) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 13) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 13,.rip]; simp; exact ne) rfl)⟩

private theorem pc1a67 (h : ToolsTrace.Cursor body19ce origin s 0x1a67) :
    ∃ t, ToolsTrace.Cursor body19ce origin t 0x1a7a ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1a7a
    (jmp_rel8_effect_step_data 0x100001a67 0x11 (Nat.lt_of_lt_of_le (by decide) wide))
    (jmp_rel8_effect_exact_data 0x100001a67 0x11 (Nat.lt_of_lt_of_le (by decide) wide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

private theorem pc1a70 (h : ToolsTrace.Cursor body19ce origin s 0x1a70) :
    ∃ t, ToolsTrace.Cursor body19ce origin t 0x1a72 ∧
      gpr t = setReg (gpr s) 0 (mergeGPR 8 1 (gpr s 0)) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1a72
    (mov_r8_imm8_effect_step 0x100001a70 0xb0 (by decide) 0x1)
    (mov_r8_imm8_effect_exact 0x100001a70 0xb0 (by decide) 0x1)
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 0) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)⟩

private theorem pc1a72 (h : ToolsTrace.Cursor body19ce origin s 0x1a72) :
    ∃ t, ToolsTrace.Cursor body19ce origin t 0x1a74 ∧
      gpr t = gpr s ∧ cond t 4 = (octet s 0 == 0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1a74
    (test_r8_r8_effect_step 0x100001a72 0xc0 (by decide) (by decide) (by decide))
    (test_r8_r8_effect_exact 0x100001a72 0xc0 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl,?_⟩
  have z : (JobChannel.CoreTransfer.status t).ZF = ((octet s 0 &&& octet s 0) == 0) := e.flags.2.2.2.1
  rw [JobChannel.CoreTransfer.cond,condHolds_4,z,BitVec.and_self]

private theorem pc1a74 (h : ToolsTrace.Cursor body19ce origin s 0x1a74) :
    ∃ t, ToolsTrace.Cursor body19ce origin t (if cond s 4 then 0x1b0f else 0x1a7a) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 4 then 0x1b0f else 0x1a7a)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001a74) (jcc_rel32_effect_step 0x100001a74 4 0x95) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) wide⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001a74) (jcc_rel32_effect_exact 0x100001a74 4 0x95) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) wide⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x1b0f else pcAt 0x1a7a) = _
                          cases cond s 4 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

private theorem pc1a7a (h : ToolsTrace.Cursor body19ce origin s 0x1a7a) :
    ∃ t, ToolsTrace.Cursor body19ce origin t 0x1a7f ∧
      gpr t = setReg (gpr s) 2 8192 := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1a7f
    (mov_r32_imm32_effect_step 0x100001a7a 0xba (by decide) 0x2000)
    (mov_r32_imm32_effect_exact 0x100001a7a 0xba (by decide) 0x2000)
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 2) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl)⟩

private theorem pc1a7f (h : ToolsTrace.Cursor body19ce origin s 0x1a7f) :
    ∃ t, ToolsTrace.Cursor body19ce origin t 0x1a84 ∧
      gpr t = setReg (gpr s) 0 11 := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1a84
    (mov_r32_imm32_effect_step 0x100001a7f 0xb8 (by decide) 0xb)
    (mov_r32_imm32_effect_exact 0x100001a7f 0xb8 (by decide) 0xb)
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 0) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)⟩

private theorem pc1a84 (h : ToolsTrace.Cursor body19ce origin s 0x1a84) :
    ∃ t, ToolsTrace.Cursor body19ce origin t 0x1a87 ∧
      gpr t = setReg (gpr s) 7 (gpr s 14) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1a87
    (mov_r64_r64_effect_step 0x100001a84 0x4c 0xf7 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100001a84 0x4c 0xf7 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 7) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl)⟩

private theorem pc1a87 (h : ToolsTrace.Cursor body19ce origin s 0x1a87) :
    ∃ t, ToolsTrace.Cursor body19ce origin t 0x1a8a ∧
      gpr t = setReg (gpr s) 6 (gpr s 15) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1a8a
    (mov_r64_r64_effect_step 0x100001a87 0x4c 0xfe (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100001a87 0x4c 0xfe (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 6) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl)⟩

private theorem pc1a8c (h : ToolsTrace.Cursor body19ce origin s 0x1a8c) :
    ∃ t, ToolsTrace.Cursor body19ce origin t 0x1a8f ∧
      gpr t = setReg (gpr s) 12 (gpr s 0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1a8f
    (mov_r64_r64_effect_step 0x100001a8c 0x49 0xc4 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100001a8c 0x49 0xc4 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 12) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 12,.rip]; simp; exact ne) rfl)⟩

private theorem pc1a8f (h : ToolsTrace.Cursor body19ce origin s 0x1a8f) :
    ∃ t, ToolsTrace.Cursor body19ce origin t 0x1a92 ∧
      gpr t = gpr s ∧ cond t 8 = (gpr s 0).msb ∧ cond t 4 = (gpr s 0 == 0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1a92
    (test_r64_r64_effect_step 0x100001a8f 0x48 0xc0 (by decide) (by decide))
    (test_r64_r64_effect_exact 0x100001a8f 0x48 0xc0 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl,?_⟩
  constructor
  · have z : (JobChannel.CoreTransfer.status t).SF = (gpr s 0 &&& gpr s 0).msb := e.flags.2.2.2.2.1
    rw [JobChannel.CoreTransfer.cond,condHolds_8,z,BitVec.and_self]
  · have z : (JobChannel.CoreTransfer.status t).ZF = ((gpr s 0 &&& gpr s 0) == 0) := e.flags.2.2.2.1
    rw [JobChannel.CoreTransfer.cond,condHolds_4,z,BitVec.and_self]

private theorem pc1a92 (h : ToolsTrace.Cursor body19ce origin s 0x1a92) :
    ∃ t, ToolsTrace.Cursor body19ce origin t (if cond s 8 then 0x1af0 else 0x1a94) ∧
      gpr t = gpr s ∧ cond t 4 = cond s 4 := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 8 then 0x1af0 else 0x1a94)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001a92) (jcc_rel8_effect_step 0x100001a92 8 0x5c) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) wide⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001a92) (jcc_rel8_effect_exact 0x100001a92 8 0x5c) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) wide⟩))
    h.rip rfl rfl rfl (by change (if cond s 8 then pcAt 0x1af0 else pcAt 0x1a94) = _
                          cases cond s 8 <;> rfl)
  refine ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl,?_⟩
  have f : JobChannel.CoreTransfer.status t = JobChannel.CoreTransfer.status s :=
    e.agrees.agree .flags (by change _ ∉ [Component.rip]; decide) rfl
  rw [JobChannel.CoreTransfer.cond,JobChannel.CoreTransfer.cond,f]

private theorem pc1a94 (h : ToolsTrace.Cursor body19ce origin s 0x1a94) :
    ∃ t, ToolsTrace.Cursor body19ce origin t (if cond s 4 then 0x1b05 else 0x1a96) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 4 then 0x1b05 else 0x1a96)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001a94) (jcc_rel8_effect_step 0x100001a94 4 0x6f) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) wide⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001a94) (jcc_rel8_effect_exact 0x100001a94 4 0x6f) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) wide⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x1b05 else pcAt 0x1a96) = _
                          cases cond s 4 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

private theorem pc1a96 (h : ToolsTrace.Cursor body19ce origin s 0x1a96) :
    ∃ t, ToolsTrace.Cursor body19ce origin t 0x1a98 ∧
      gpr t = setReg (gpr s) 3 ((dword s 3 ^^^ dword s 3).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1a98
    (xor_r32_r32_effect_step 0x100001a96 0xdb (by decide))
    (xor_r32_r32_effect_exact 0x100001a96 0xdb (by decide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 3) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 3,.flags,.rip]; simp; exact ne) rfl)⟩

private theorem pc1a98 (h : ToolsTrace.Cursor body19ce origin s 0x1a98) :
    ∃ t, ToolsTrace.Cursor body19ce origin t 0x1abb ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1abb
    (jmp_rel8_effect_step_data 0x100001a98 0x21 (Nat.lt_of_lt_of_le (by decide) wide))
    (jmp_rel8_effect_exact_data 0x100001a98 0x21 (Nat.lt_of_lt_of_le (by decide) wide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

private theorem pc1aff (h : ToolsTrace.Cursor body19ce origin s 0x1aff) :
    ∃ t, ToolsTrace.Cursor body19ce origin t 0x1b01 ∧
      gpr t = setReg (gpr s) 0 ((dword s 0 ^^^ dword s 0).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1b01
    (xor_r32_r32_effect_step 0x100001aff 0xc0 (by decide))
    (xor_r32_r32_effect_exact 0x100001aff 0xc0 (by decide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 0) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl)⟩

private theorem pc1b01 (h : Binary.Site body19ce s 0x1b01) (w : DataWritable s (flag s) 8) :
    ∃ t, ToolsTrace.PutBlock s t 0x1b05 (flag s) (gpr s 0) := by
  refine ToolsTrace.putBlock h 0x1b05 w (gpr s 0)
    (mov_m64_r64_effect_step_data 0x100001b01 0x48 (by decide) 0 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x100001b01 0x48 (by decide) 0 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM64R64Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM64R64Effect]) rfl)

private theorem pc1b05 (h : ToolsTrace.Cursor body19ce origin s 0x1b05) :
    ∃ t, ToolsTrace.Cursor body19ce origin t 0x1b07 ∧
      gpr t = setReg (gpr s) 0 ((dword s 0 ^^^ dword s 0).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1b07
    (xor_r32_r32_effect_step 0x100001b05 0xc0 (by decide))
    (xor_r32_r32_effect_exact 0x100001b05 0xc0 (by decide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 0) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl)⟩

private theorem pc1b07 (h : ToolsTrace.Cursor body19ce origin s 0x1b07) :
    ∃ t, ToolsTrace.Cursor body19ce origin t 0x1b09 ∧
      gpr t = gpr s ∧ cond t 5 = !(octet s 0 == 0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1b09
    (test_r8_r8_effect_step 0x100001b07 0xc0 (by decide) (by decide) (by decide))
    (test_r8_r8_effect_exact 0x100001b07 0xc0 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl,?_⟩
  have z : (JobChannel.CoreTransfer.status t).ZF = ((octet s 0 &&& octet s 0) == 0) := e.flags.2.2.2.1
  rw [JobChannel.CoreTransfer.cond,condHolds_5,z,BitVec.and_self]

private theorem pc1b09 (h : ToolsTrace.Cursor body19ce origin s 0x1b09) :
    ∃ t, ToolsTrace.Cursor body19ce origin t (if cond s 5 then 0x1a7a else 0x1b0f) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 5 then 0x1a7a else 0x1b0f)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001b09) (jcc_rel32_effect_step 0x100001b09 5 0xffffff6b) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) wide⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001b09) (jcc_rel32_effect_exact 0x100001b09 5 0xffffff6b) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) wide⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0x1a7a else pcAt 0x1b0f) = _
                          cases cond s 5 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

private theorem pc1b0f (h : ToolsTrace.Cursor body19ce origin s 0x1b0f) :
    ∃ t, ToolsTrace.Cursor body19ce origin t 0x1b14 ∧
      gpr t = setReg (gpr s) 0 5 := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1b14
    (mov_r32_imm32_effect_step 0x100001b0f 0xb8 (by decide) 0x5)
    (mov_r32_imm32_effect_exact 0x100001b0f 0xb8 (by decide) 0x5)
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 0) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)⟩

private theorem pc1b14 (h : ToolsTrace.Cursor body19ce origin s 0x1b14) :
    ∃ t, ToolsTrace.Cursor body19ce origin t 0x1b17 ∧
      gpr t = setReg (gpr s) 7 (gpr s 14) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1b17
    (mov_r64_r64_effect_step 0x100001b14 0x4c 0xf7 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100001b14 0x4c 0xf7 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 7) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl)⟩

theorem traces : Traces where
  opening h := by
    obtain ⟨a,pa,ea⟩ := pc1a2f h.tracked
    obtain ⟨b,pb,eb⟩ := pc1a36 pa
    obtain ⟨c,pc,ec⟩ := pc1a39 pb
    obtain ⟨d,pd,ed⟩ := pc1a3e pc
    obtain ⟨e,pe,ee⟩ := pc1a40 pd
    refine ⟨e,pe,?_⟩
    rw [ee,ed,ec,eb,ea,BitVec.xor_self,BitVec.xor_self,BitVec.xor_self]
    rfl
  opened h ok := by
    obtain ⟨a,pa,ea⟩ := pc1a44 h.tracked
    obtain ⟨b,pb,eb,sf,_⟩ := pc1a47 pa
    obtain ⟨c,pc,ec⟩ := pc1a4a pb
    have pos : cond b 8 = false := by rw [sf,ea]; exact ok
    rw [pos] at pc
    obtain ⟨t,pt,et⟩ := pc1a50 pc
    exact ⟨t,pt,by rw [et,ec,eb,ea]⟩
  denied h err := by
    obtain ⟨a,pa,ea⟩ := pc1a44 h.tracked
    obtain ⟨b,pb,eb,sf,_⟩ := pc1a47 pa
    obtain ⟨c,pc,ec⟩ := pc1a4a pb
    have neg : cond b 8 = true := by rw [sf,ea]; exact err
    rw [neg] at pc
    exact ⟨c,pc,by rw [ec,eb,ea]⟩
  save := pc1a55
  first h := by
    obtain ⟨a,pa,ea⟩ := pc1a59 h.tracked
    obtain ⟨b,pb,eb⟩ := pc1a60 pa
    obtain ⟨c,pc,ec⟩ := pc1a67 pb
    exact ⟨c,pc,by rw [ec,eb,ea]⟩
  again h := by
    obtain ⟨a,pa,ea⟩ := pc1a70 h.tracked
    obtain ⟨b,pb,eb,test⟩ := pc1a72 pa
    obtain ⟨c,pc,ec⟩ := pc1a74 pb
    have one : octet a 0 = 1 := by rw [octet,ea]; exact setWidth_mergeGPR8 _ _
    rw [test,one] at pc
    exact ⟨c,pc,by rw [ec,eb,ea]⟩
  request h := by
    obtain ⟨a,pa,ea⟩ := pc1a7a h.tracked
    obtain ⟨b,pb,eb⟩ := pc1a7f pa
    obtain ⟨c,pc,ec⟩ := pc1a84 pb
    obtain ⟨d,pd,ed⟩ := pc1a87 pc
    exact ⟨d,pd,by rw [ed,ec,eb,ea]; rfl⟩
  failed h err := by
    obtain ⟨a,pa,ea⟩ := pc1a8c h.tracked
    obtain ⟨b,pb,eb,sf,_⟩ := pc1a8f pa
    obtain ⟨c,pc,ec,_⟩ := pc1a92 pb
    have neg : cond b 8 = true := by rw [sf,ea]; exact err
    rw [neg] at pc
    exact ⟨c,pc,by rw [ec,eb,ea]⟩
  eof h ret := by
    obtain ⟨a,pa,ea⟩ := pc1a8c h.tracked
    obtain ⟨b,pb,eb,sf,zf⟩ := pc1a8f pa
    obtain ⟨c,pc,ec,zc⟩ := pc1a92 pb
    have zero : gpr a 0 = 0 := by rw [ea]; exact ret
    rw [sf,zero] at pc
    obtain ⟨d,pd,ed⟩ := pc1a94 pc
    rw [zc,zf,zero] at pd
    exact ⟨d,pd,by rw [ed,ec,eb,ea]⟩
  entries h pos nz := by
    obtain ⟨a,pa,ea⟩ := pc1a8c h.tracked
    obtain ⟨b,pb,eb,sf,zf⟩ := pc1a8f pa
    obtain ⟨c,pc,ec,zc⟩ := pc1a92 pb
    have ok : cond b 8 = false := by rw [sf,ea]; exact pos
    rw [ok] at pc
    obtain ⟨d,pd,ed⟩ := pc1a94 pc
    have ne : gpr a 0 ≠ 0 := by rw [ea]; exact nz
    simp only [zc,zf,beq_iff_eq,ne,ite_false] at pd
    obtain ⟨e,pe,ee⟩ := pc1a96 pd
    obtain ⟨f,pf,ef⟩ := pc1a98 pe
    exact ⟨f,pf,by rw [ef,ee,ed,ec,eb,ea,BitVec.xor_self]; rfl⟩
  clear {s} h w := by
    obtain ⟨a,pa,ea⟩ := pc1aff h.tracked
    rw [BitVec.xor_self] at ea
    have fl : flag a = flag s := by rw [flag,ea]; rfl
    have wa : DataWritable a (flag a) 8 := fl.symm ▸ w.of_external_eq pa.mem
    obtain ⟨t,put⟩ := pc1b01 pa.toSite wa
    rw [fl,show gpr a 0 = 0 by rw [ea]; rfl] at put
    exact ⟨a,t,pa,ea,put⟩
  close h := by
    obtain ⟨a,pa,ea⟩ := pc1b05 h.tracked
    obtain ⟨b,pb,eb,test⟩ := pc1b07 pa
    obtain ⟨c,pc,ec⟩ := pc1b09 pb
    have zero : octet a 0 = 0 := by rw [octet,ea,BitVec.xor_self]; rfl
    rw [test,zero] at pc
    obtain ⟨d,pd,ed⟩ := pc1b0f pc
    obtain ⟨e,pe,ee⟩ := pc1b14 pd
    refine ⟨e,pe,?_⟩
    rw [ee,ed,ec,eb,ea]
    funext j
    by_cases hj : j = 0
    · subst j; rfl
    · have keep : (14 : Reg) ≠ 0 := by decide
      simp only [setReg,ite_eq_right hj,ite_eq_right keep]

end Harness.Proofs.ProcessWorkspace.WorkList
