import Harness.Proofs.ProcessResultsCapacity
import X86Proofs.Instructions.Shr.Generated.Cl.Triple

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2500000

namespace JobChannel.HTTPS.Agent.ProcessResults.Stat.Hex
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared

def region : Region := ⟨0x14f0,
   [0x85,0xd2,0x0f,0x8e,0xad,0x00,0x00,0x00,0x55,0x48,0x89,0xe5,0x41,0x56,0x53,0x89,
    0xd0,0x48,0x8d,0x15,0x18,0x1f,0x00,0x00,0x45,0x31,0xc0,0xeb,0x14,0x0f,0x1f,0x00,
    0x4c,0x01,0x5f,0x08,0x48,0x83,0xf8,0x01,0x4c,0x89,0xc8,0x0f,0x8e,0x80,0x00,0x00,
    0x00,0x4c,0x8d,0x48,0xff,0x42,0x8d,0x0c,0x8d,0x00,0x00,0x00,0x00,0x49,0x89,0xf2,
    0x49,0xd3,0xea,0x41,0x83,0xe2,0x0f,0x48,0x8b,0x4f,0x08,0x4c,0x8b,0x5f,0x10,0x4c,
    0x8d,0x71,0x01,0x48,0x89,0xcb,0x48,0xf7,0xd3,0x4c,0x01,0xdb,0x4d,0x39,0xf3,0x49,
    0x0f,0x46,0xd8,0x45,0x0f,0xb6,0x14,0x12,0x41,0xbb,0x01,0x00,0x00,0x00,0x48,0x85,
    0xdb,0x74,0x0d,0x4d,0x85,0xdb,0x75,0x17,0xeb,0xa6,0x66,0x0f,0x1f,0x44,0x00,0x00,
    0xc7,0x47,0x18,0x01,0x00,0x00,0x00,0x49,0x89,0xdb,0x4d,0x85,0xdb,0x74,0x91,0x48,
    0x03,0x0f,0x31,0xdb,0x66,0x66,0x66,0x2e,0x0f,0x1f,0x84,0x00,0x00,0x00,0x00,0x00,
    0x44,0x88,0x14,0x19,0x48,0xff,0xc3,0x49,0x39,0xdb,0x75,0xf4,0xe9,0x6f,0xff,0xff,
    0xff,0x5b,0x41,0x5e,0x5d,0xc3]⟩

theorem found : region.found ToolsElf.image := ToolsElf.sectionAt (by decide +kernel)

variable {s t origin : CPU}

theorem pc14f0 (h : ToolsTrace.Cursor region origin s 0x14f0) (one : gpr s 2 = 1) :
    ∃ t, ToolsTrace.Cursor region origin t 0x14f2 ∧ gpr t = gpr s ∧
      cond t 14 = false := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x14f2
    (test_r32_r32_effect_step 0x1000014f0 0xd2 (by decide))
    (test_r32_r32_effect_exact 0x1000014f0 0xd2 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl,?_⟩
  have z : (CoreTransfer.status t).ZF = (dword s 2 &&& dword s 2 == 0) := e.flags.2.2.2.1
  have sign : (CoreTransfer.status t).SF = (dword s 2 &&& dword s 2).msb := e.flags.2.2.2.2.1
  have ov : (CoreTransfer.status t).OF = false := e.flags.2.2.2.2.2
  rw [CoreTransfer.cond,condHolds_14,z,sign,ov,dword,one]
  rfl

theorem pc14f2 (h : ToolsTrace.Cursor region origin s 0x14f2) (way : cond s 14 = false) :
    ∃ t, ToolsTrace.Cursor region origin t 0x14f8 ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x14f8
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000014f2)
      (jcc_rel32_effect_step 0x1000014f2 14 0xad)
      (fun _ ip => ⟨ip,fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000014f2)
      (jcc_rel32_effect_exact 0x1000014f2 14 0xad)
      (fun _ ip => ⟨ip,fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    h.rip rfl rfl rfl (by change (if cond s 14 then pcAt 0x15a5 else pcAt 0x14f8) = _; rw [way]; rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

theorem pc14f9 (h : ToolsTrace.Cursor region origin s 0x14f9) :
    ∃ t, ToolsTrace.Cursor region origin t 0x14fc ∧ gpr t = setReg (gpr s) 5 (gpr s 4) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x14fc
    (mov_r64_r64_effect_step 0x1000014f9 0x48 0xe5 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x1000014f9 0x48 0xe5 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 5) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 5,.rip]; simp; exact ne) rfl)⟩

theorem pc14ff (h : ToolsTrace.Cursor region origin s 0x14ff) :
    ∃ t, ToolsTrace.Cursor region origin t 0x1501 ∧ gpr t = setReg (gpr s) 0 ((dword s 2).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1501
    (mov_r32_r32_effect_step 0x1000014ff 0xd0 (by decide))
    (mov_r32_r32_effect_exact 0x1000014ff 0xd0 (by decide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 0) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)⟩

theorem pc1501 (h : ToolsTrace.Cursor region origin s 0x1501) :
    ∃ t, ToolsTrace.Cursor region origin t 0x1508 ∧ gpr t = setReg (gpr s) 2 (0x100003420) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1508
    (lea_r64_effect_step 0x100001501 0x48 (by decide) 2 (.rip 0x1f18) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100001501 0x48 (by decide) 2 (.rip 0x1f18) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 2) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl)⟩

theorem pc1508 (h : ToolsTrace.Cursor region origin s 0x1508) :
    ∃ t, ToolsTrace.Cursor region origin t 0x150b ∧ gpr t = setReg (gpr s) 8 ((dword s 8 ^^^ dword s 8).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x150b
    (xor_r32_r32_rex_effect_step 0x100001508 0x45 0xc0 (by decide) (by decide))
    (xor_r32_r32_rex_effect_exact 0x100001508 0x45 0xc0 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 8) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 8,.flags,.rip]; simp; exact ne) rfl)⟩

theorem pc150b (h : ToolsTrace.Cursor region origin s 0x150b) :
    ∃ t, ToolsTrace.Cursor region origin t 0x1521 ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1521
    (jmp_rel8_effect_step_data 0x10000150b 0x14 (Nat.lt_of_lt_of_le (by decide) h.wide))
    (jmp_rel8_effect_exact_data 0x10000150b 0x14 (Nat.lt_of_lt_of_le (by decide) h.wide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

theorem pc1521 (h : ToolsTrace.Cursor region origin s 0x1521) :
    ∃ t, ToolsTrace.Cursor region origin t 0x1525 ∧ gpr t = setReg (gpr s) 9 (gpr s 0 + (-1#64)) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1525
    (lea_r64_effect_step 0x100001521 0x4c (by decide) 1 (.base 0 (.d8 0xff)) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100001521 0x4c (by decide) 1 (.base 0 (.d8 0xff)) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 9) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 9,.rip]; simp; exact ne) rfl)⟩

theorem pc1525 (h : ToolsTrace.Cursor region origin s 0x1525) :
    ∃ t, ToolsTrace.Cursor region origin t 0x152d ∧ gpr t = setReg (gpr s) 1 ((((gpr s 9 <<< 2) + 0).setWidth 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x152d
    (lea_r32_rex_effect_step 0x100001525 0x42 (by decide) 1 (.abs (some 9) 2 0) (by decide) (by decide) (by decide))
    (lea_r32_rex_effect_exact 0x100001525 0x42 (by decide) 1 (.abs (some 9) 2 0) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 1) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl)⟩

theorem pc152d (h : ToolsTrace.Cursor region origin s 0x152d) :
    ∃ t, ToolsTrace.Cursor region origin t 0x1530 ∧ gpr t = setReg (gpr s) 10 (gpr s 6) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1530
    (mov_r64_r64_effect_step 0x10000152d 0x49 0xf2 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x10000152d 0x49 0xf2 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 10) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 10,.rip]; simp; exact ne) rfl)⟩

theorem pc1530 (h : ToolsTrace.Cursor region origin s 0x1530) :
    ∃ t, ToolsTrace.Cursor region origin t 0x1533 ∧ gpr t = setReg (gpr s) 10 (gpr s 10 >>> shiftCount 64 (octet s 1)) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1533
    (shr_r64_cl_effect_step 0x100001530 0x49 0xea (by decide) (by decide) (by decide))
    (shr_r64_cl_effect_exact 0x100001530 0x49 0xea (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 10) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 10,.flags,.rip]; simp; exact ne) rfl)⟩

theorem pc1533 (h : ToolsTrace.Cursor region origin s 0x1533) :
    ∃ t, ToolsTrace.Cursor region origin t 0x1537 ∧ gpr t = setReg (gpr s) 10 ((dword s 10 &&& 0xf).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1537
    (and_r32_imm8_rex_effect_step 0x100001533 0x41 0xe2 0xf (by decide) (by decide) (by decide))
    (and_r32_imm8_rex_effect_exact 0x100001533 0x41 0xe2 0xf (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 10) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 10,.flags,.rip]; simp; exact ne) rfl)⟩

theorem pc1537 (h : ToolsTrace.Cursor region origin s 0x1537) (rd : DataReadable s (gpr s 7 + 8) 8) :
    ∃ t, ToolsTrace.Cursor region origin t 0x153b ∧ gpr t = setReg (gpr s) 1 (memLoad s.external (gpr s 7 + 8) 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x153b
    (mov_r64_m64_effect_step_data 0x100001537 0x48 (by decide) 1 (.base 7 (.d8 8)) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x100001537 0x48 (by decide) 1 (.base 7 (.d8 8)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 1) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl)⟩

theorem pc153b (h : ToolsTrace.Cursor region origin s 0x153b) (rd : DataReadable s (gpr s 7 + 16) 8) :
    ∃ t, ToolsTrace.Cursor region origin t 0x153f ∧ gpr t = setReg (gpr s) 11 (memLoad s.external (gpr s 7 + 16) 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x153f
    (mov_r64_m64_effect_step_data 0x10000153b 0x4c (by decide) 3 (.base 7 (.d8 16)) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x10000153b 0x4c (by decide) 3 (.base 7 (.d8 16)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 11) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 11,.rip]; simp; exact ne) rfl)⟩

theorem pc153f (h : ToolsTrace.Cursor region origin s 0x153f) :
    ∃ t, ToolsTrace.Cursor region origin t 0x1543 ∧ gpr t = setReg (gpr s) 14 (gpr s 1 + 1) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1543
    (lea_r64_effect_step 0x10000153f 0x4c (by decide) 6 (.base 1 (.d8 1)) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x10000153f 0x4c (by decide) 6 (.base 1 (.d8 1)) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 14) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 14,.rip]; simp; exact ne) rfl)⟩

theorem pc1543 (h : ToolsTrace.Cursor region origin s 0x1543) :
    ∃ t, ToolsTrace.Cursor region origin t 0x1546 ∧ gpr t = setReg (gpr s) 3 (gpr s 1) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1546
    (mov_r64_r64_effect_step 0x100001543 0x48 0xcb (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100001543 0x48 0xcb (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 3) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 3,.rip]; simp; exact ne) rfl)⟩

theorem pc1546 (h : ToolsTrace.Cursor region origin s 0x1546) :
    ∃ t, ToolsTrace.Cursor region origin t 0x1549 ∧ gpr t = setReg (gpr s) 3 (~~~(gpr s 3)) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1549
    (not_r64_effect_step 0x100001546 0x48 0xd3 (by decide) (by decide) (by decide))
    (not_r64_effect_exact 0x100001546 0x48 0xd3 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 3) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 3,.rip]; simp; exact ne) rfl)⟩

theorem pc1549 (h : ToolsTrace.Cursor region origin s 0x1549) :
    ∃ t, ToolsTrace.Cursor region origin t 0x154c ∧ gpr t = setReg (gpr s) 3 (gpr s 3 + gpr s 11) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x154c
    (add_r64_r64_effect_step 0x100001549 0x4c 0xdb (by decide) (by decide))
    (add_r64_r64_effect_exact 0x100001549 0x4c 0xdb (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 3) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 3,.flags,.rip]; simp; exact ne) rfl)⟩

theorem pc154c (h : ToolsTrace.Cursor region origin s 0x154c) :
    ∃ t, ToolsTrace.Cursor region origin t 0x154f ∧ gpr t = gpr s ∧
      cond t 6 = decide ((gpr s 11).toNat ≤ (gpr s 14).toNat) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x154f
    (cmp_r64_r64_effect_step 0x10000154c 0x4d 0xf3 (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x10000154c 0x4d 0xf3 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl,?_⟩
  have f : CoreTransfer.status t = cmpSpec (gpr s 11) (gpr s 14) := sameFlags e.flags
  rw [CoreTransfer.cond,condHolds_6,f,Refine.cmpSpec_CF,cmpSpec_ZF,Refine.toNat_lt_or_beq]

theorem pc154f (h : ToolsTrace.Cursor region origin s 0x154f) (way : cond s 6 = false) :
    ∃ t, ToolsTrace.Cursor region origin t 0x1553 ∧ gpr t = setReg (gpr s) 3 (gpr s 3) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1553
    (cmov_r64_r64_effect_step 0x10000154f 6 0x49 (by decide) 0xd8 (by decide) false)
    (cmov_r64_r64_effect_exact 0x10000154f 6 0x49 (by decide) 0xd8 (by decide) false)
    ⟨h.rip,way⟩ rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 3) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 3,.rip]; simp; exact ne) rfl)⟩

theorem pc1553 (h : ToolsTrace.Cursor region origin s 0x1553) (rd : DataReadable s (gpr s 10 + (gpr s 2 <<< 0) + 0) 1) :
    ∃ t, ToolsTrace.Cursor region origin t 0x1558 ∧ gpr t = setReg (gpr s) 10 ((memLoad s.external (gpr s 10 + (gpr s 2 <<< 0) + 0) 8).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1558
    (movzx_r32_m8_rex_effect_step_data 0x100001553 0x45 (by decide) 2 (.sib 10 (some 2) 0 .none) (by decide) (by decide) (by decide))
    (movzx_r32_m8_rex_effect_exact_data 0x100001553 0x45 (by decide) 2 (.sib 10 (some 2) 0 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 10) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 10,.rip]; simp; exact ne) rfl)⟩

theorem pc1558 (h : ToolsTrace.Cursor region origin s 0x1558) :
    ∃ t, ToolsTrace.Cursor region origin t 0x155e ∧ gpr t = setReg (gpr s) 11 (1) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x155e
    (mov_r32_imm32_rex_effect_step 0x100001558 0x41 0xbb (by decide) (by decide) 0x1)
    (mov_r32_imm32_rex_effect_exact 0x100001558 0x41 0xbb (by decide) (by decide) 0x1)
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 11) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 11,.rip]; simp; exact ne) rfl)⟩

theorem pc155e (h : ToolsTrace.Cursor region origin s 0x155e) :
    ∃ t, ToolsTrace.Cursor region origin t 0x1561 ∧ gpr t = gpr s ∧
      cond t 4 = (gpr s 3 == 0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1561
    (test_r64_r64_effect_step 0x10000155e 0x48 0xdb (by decide) (by decide))
    (test_r64_r64_effect_exact 0x10000155e 0x48 0xdb (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl,?_⟩
  have z : (CoreTransfer.status t).ZF = (gpr s 3 &&& gpr s 3 == 0) := e.flags.2.2.2.1
  rw [CoreTransfer.cond,condHolds_4,z,BitVec.and_self]

theorem pc1563 (h : ToolsTrace.Cursor region origin s 0x1563) :
    ∃ t, ToolsTrace.Cursor region origin t 0x1566 ∧ gpr t = gpr s ∧
      cond t 5 = !(gpr s 11 == 0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1566
    (test_r64_r64_effect_step 0x100001563 0x4d 0xdb (by decide) (by decide))
    (test_r64_r64_effect_exact 0x100001563 0x4d 0xdb (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl,?_⟩
  have z : (CoreTransfer.status t).ZF = (gpr s 11 &&& gpr s 11 == 0) := e.flags.2.2.2.1
  rw [CoreTransfer.cond,condHolds_5,z,BitVec.and_self]

theorem pc1561 (h : ToolsTrace.Cursor region origin s 0x1561) (way : cond s 4 = false) :
    ∃ t, ToolsTrace.Cursor region origin t 0x1563 ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1563
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001561)
      (jcc_rel8_effect_step 0x100001561 4 0xd)
      (fun _ ip => ⟨ip,fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001561)
      (jcc_rel8_effect_exact 0x100001561 4 0xd)
      (fun _ ip => ⟨ip,fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x1570 else pcAt 0x1563) = _; rw [way]; rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

theorem pc1566 (h : ToolsTrace.Cursor region origin s 0x1566) (way : cond s 5 = true) :
    ∃ t, ToolsTrace.Cursor region origin t 0x157f ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x157f
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001566)
      (jcc_rel8_effect_step 0x100001566 5 0x17)
      (fun _ ip => ⟨ip,fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001566)
      (jcc_rel8_effect_exact 0x100001566 5 0x17)
      (fun _ ip => ⟨ip,fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0x157f else pcAt 0x1568) = _; rw [way]; rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

theorem pc157f (h : ToolsTrace.Cursor region origin s 0x157f) (rd : DataReadable s (gpr s 7 + 0) 8) :
    ∃ t, ToolsTrace.Cursor region origin t 0x1582 ∧ gpr t = setReg (gpr s) 1 (gpr s 1 + memLoad s.external (gpr s 7 + 0) 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1582
    (add_r64_m64_effect_step_data 0x10000157f 0x48 (by decide) 1 (.base 7 .none) (by decide) (by decide) (by decide))
    (add_r64_m64_effect_exact_data 0x10000157f 0x48 (by decide) 1 (.base 7 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 1) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl)⟩

theorem pc1582 (h : ToolsTrace.Cursor region origin s 0x1582) :
    ∃ t, ToolsTrace.Cursor region origin t 0x1584 ∧ gpr t = setReg (gpr s) 3 ((dword s 3 ^^^ dword s 3).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1584
    (xor_r32_r32_effect_step 0x100001582 0xdb (by decide))
    (xor_r32_r32_effect_exact 0x100001582 0xdb (by decide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 3) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 3,.flags,.rip]; simp; exact ne) rfl)⟩

theorem pc1584 (h : ToolsTrace.Cursor region origin s 0x1584) :
    ∃ t, ToolsTrace.Cursor region origin t 0x1590 ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1590
    (nop_m_effect_step 0x100001584 [0x66,0x66,0x66,0x2e] (by decide) (by decide) (.sib 0 (some 0) 0 (.d32 0)) (by decide) (by decide) (by decide))
    (nop_m_effect_exact 0x100001584 [0x66,0x66,0x66,0x2e] (by decide) (by decide) (.sib 0 (some 0) 0 (.d32 0)) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

theorem pc1594 (h : ToolsTrace.Cursor region origin s 0x1594) :
    ∃ t, ToolsTrace.Cursor region origin t 0x1597 ∧ gpr t = setReg (gpr s) 3 (gpr s 3 + 1) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1597
    (inc_r64_effect_step 0x100001594 0x48 0xc3 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x100001594 0x48 0xc3 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 3) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 3,.flags,.rip]; simp; exact ne) rfl)⟩

theorem pc1597 (h : ToolsTrace.Cursor region origin s 0x1597) :
    ∃ t, ToolsTrace.Cursor region origin t 0x159a ∧ gpr t = gpr s ∧
      cond t 5 = !(gpr s 11 == gpr s 3) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x159a
    (cmp_r64_r64_effect_step 0x100001597 0x49 0xdb (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x100001597 0x49 0xdb (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl,?_⟩
  have f : CoreTransfer.status t = cmpSpec (gpr s 11) (gpr s 3) := sameFlags e.flags
  rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

theorem pc159a (h : ToolsTrace.Cursor region origin s 0x159a) (way : cond s 5 = false) :
    ∃ t, ToolsTrace.Cursor region origin t 0x159c ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x159c
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000159a)
      (jcc_rel8_effect_step 0x10000159a 5 0xf4)
      (fun _ ip => ⟨ip,fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000159a)
      (jcc_rel8_effect_exact 0x10000159a 5 0xf4)
      (fun _ ip => ⟨ip,fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0x1590 else pcAt 0x159c) = _; rw [way]; rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

theorem pc159c (h : ToolsTrace.Cursor region origin s 0x159c) :
    ∃ t, ToolsTrace.Cursor region origin t 0x1510 ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1510
    (jmp_rel32_effect_step_data 0x10000159c 0xffffff6f (Nat.lt_of_lt_of_le (by decide) h.wide))
    (jmp_rel32_effect_exact_data 0x10000159c 0xffffff6f (Nat.lt_of_lt_of_le (by decide) h.wide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

theorem pc1514 (h : ToolsTrace.Cursor region origin s 0x1514) :
    ∃ t, ToolsTrace.Cursor region origin t 0x1518 ∧ gpr t = gpr s ∧
      cond t 14 = decide ((gpr s 0).toInt ≤ (1 : Word).toInt) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1518
    (cmp_r64_imm8_effect_step 0x100001514 0x48 0xf8 0x1 (by decide) (by decide) (by decide))
    (cmp_r64_imm8_effect_exact 0x100001514 0x48 0xf8 0x1 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl,?_⟩
  have f : CoreTransfer.status t = cmpSpec (gpr s 0) 1 := sameFlags e.flags
  rw [CoreTransfer.cond,condHolds_14,f,cmpSpec_ZF,Refine.cmpSpec_lt,Refine.beq_or_toInt_lt]

theorem pc1518 (h : ToolsTrace.Cursor region origin s 0x1518) :
    ∃ t, ToolsTrace.Cursor region origin t 0x151b ∧ gpr t = setReg (gpr s) 0 (gpr s 9) ∧
      cond t 14 = cond s 14 := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x151b
    (mov_r64_r64_effect_step 0x100001518 0x4c 0xc8 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100001518 0x4c 0xc8 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 0) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl),?_⟩
  have same : CoreTransfer.status t = CoreTransfer.status s :=
    e.agrees.agree .flags (by change _ ∉ [Component.reg 0,.rip]; decide) rfl
  rw [CoreTransfer.cond,CoreTransfer.cond,same]

theorem pc151b (h : ToolsTrace.Cursor region origin s 0x151b) (way : cond s 14 = true) :
    ∃ t, ToolsTrace.Cursor region origin t 0x15a1 ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x15a1
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000151b)
      (jcc_rel32_effect_step 0x10000151b 14 0x80)
      (fun _ ip => ⟨ip,fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000151b)
      (jcc_rel32_effect_exact 0x10000151b 14 0x80)
      (fun _ ip => ⟨ip,fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    h.rip rfl rfl rfl (by change (if cond s 14 then pcAt 0x15a1 else pcAt 0x1521) = _; rw [way]; rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

end JobChannel.HTTPS.Agent.ProcessResults.Stat.Hex
