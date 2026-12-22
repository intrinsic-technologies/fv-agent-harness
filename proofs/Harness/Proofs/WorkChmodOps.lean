import Harness.Proofs.WorkChmodSpec

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

namespace JobChannel.HTTPS.Agent.WorkChmod
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open ToolsElf (modeGuardCode octalCode goodMode modeBounds octalArithmetic)

variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u origin : X86.State σ}

theorem at1e7f (h : ToolsTrace.Cursor modeGuardCode origin s 0x1e7f) :
    ∃ t, ToolsTrace.Cursor modeGuardCode origin t 0x1e86 ∧
      gpr t = setReg (gpr s) 7 (0x100030210) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1e86
    (lea_r64_effect_step 0x100001e7f 0x48 (by decide) 7 (.rip 0x2e38a) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100001e7f 0x48 (by decide) 7 (.rip 0x2e38a) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem call1e86 [DataModel σ] [StackModel σ] (h : Binary.Site modeGuardCode s 0x1e86)
    (room : DataWritable s (pushAddr s) 8) : ∃ t, ToolsTrace.Pushed s t 0xf70 (pcAt 0x1e8b) :=
  ToolsTrace.direct h room 0xf70 0x1e8b 0xfffff0e5 rfl rfl rfl rfl (by decide)

theorem at1e8b (h : ToolsTrace.Cursor modeGuardCode origin s 0x1e8b) :
    ∃ t, ToolsTrace.Cursor modeGuardCode origin t 0x1e8f ∧
      gpr t = setReg (gpr s) 1 ((gpr s 0 + (-0x5#64))) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1e8f
    (lea_r64_effect_step 0x100001e8b 0x48 (by decide) 1 (.base 0 (.d8 0xfb)) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100001e8b 0x48 (by decide) 1 (.base 0 (.d8 0xfb)) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem at1e8f (h : ToolsTrace.Cursor modeGuardCode origin s 0x1e8f) :
    ∃ t, ToolsTrace.Cursor modeGuardCode origin t 0x1e93 ∧
      gpr t = gpr s ∧
      cond t 2 = decide ((gpr s 1).toNat < 0xfffffffffffffffc) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1e93
    (cmp_r64_imm8_effect_step 0x100001e8f 0x48 0xf9 0xfc (by decide) (by decide) (by decide))
    (cmp_r64_imm8_effect_exact 0x100001e8f 0x48 0xf9 0xfc (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (gpr s 1) (-0x4#64) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_2,f,Refine.cmpSpec_CF]
    rfl

theorem at1e93 [DataModel σ] (h : ToolsTrace.Cursor modeGuardCode origin s 0x1e93) :
    ∃ t, ToolsTrace.Cursor modeGuardCode origin t (if cond s 2 then 0x1eaf else 0x1e95) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 2 then 0x1eaf else 0x1e95)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001e93) (jcc_rel8_effect_step 0x100001e93 2 0x1a) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001e93) (jcc_rel8_effect_exact 0x100001e93 2 0x1a) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 2 then pcAt 0x1eaf else pcAt 0x1e95) = _; cases cond s 2 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem at1e95 [DataModel σ] (h : ToolsTrace.Cursor modeGuardCode origin s 0x1e95)
    (read : DataReadable s 0x100030210 1) :
    ∃ t, ToolsTrace.Cursor modeGuardCode origin t 0x1e9c ∧
      gpr t = setReg (gpr s) 1 ((memLoad s.external 0x100030210 8).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1e9c
    (movzx_r32_m8_effect_step_data 0x100001e95 1 (.rip 0x2e374) (by decide) (by decide) (by decide))
    (movzx_r32_m8_effect_exact_data 0x100001e95 1 (.rip 0x2e374) (by decide) (by decide) (by decide))
    ⟨h.rip,read⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem at1e9c (h : ToolsTrace.Cursor modeGuardCode origin s 0x1e9c) :
    ∃ t, ToolsTrace.Cursor modeGuardCode origin t 0x1ea0 ∧
      gpr t = gpr s ∧
      cond t 5 = !(gpr s 0 == 0x4) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1ea0
    (cmp_r64_imm8_effect_step 0x100001e9c 0x48 0xf8 0x4 (by decide) (by decide) (by decide))
    (cmp_r64_imm8_effect_exact 0x100001e9c 0x48 0xf8 0x4 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (gpr s 0) 0x4 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

theorem at1ea0 [DataModel σ] (h : ToolsTrace.Cursor modeGuardCode origin s 0x1ea0) :
    ∃ t, ToolsTrace.Cursor modeGuardCode origin t (if cond s 5 then 0x1f4c else 0x1ea6) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 5 then 0x1f4c else 0x1ea6)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001ea0) (jcc_rel32_effect_step 0x100001ea0 5 0xa6) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001ea0) (jcc_rel32_effect_exact 0x100001ea0 5 0xa6) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0x1f4c else pcAt 0x1ea6) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem at1ea6 (h : ToolsTrace.Cursor modeGuardCode origin s 0x1ea6) :
    ∃ t, ToolsTrace.Cursor modeGuardCode origin t 0x1ea9 ∧
      gpr t = gpr s ∧
      cond t 4 = (octet s 1 == 0x30) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1ea9
    (cmp_r8_imm8_effect_step 0x100001ea6 0xf9 0x30 (by decide) (by decide) (by decide))
    (cmp_r8_imm8_effect_exact 0x100001ea6 0xf9 0x30 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (octet s 1) 0x30 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF]

theorem at1ea9 [DataModel σ] (h : ToolsTrace.Cursor modeGuardCode origin s 0x1ea9) :
    ∃ t, ToolsTrace.Cursor modeGuardCode origin t (if cond s 4 then 0x1f4c else 0x1eaf) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 4 then 0x1f4c else 0x1eaf)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001ea9) (jcc_rel32_effect_step 0x100001ea9 4 0x9d) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001ea9) (jcc_rel32_effect_exact 0x100001ea9 4 0x9d) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x1f4c else pcAt 0x1eaf) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem at1f4c (h : ToolsTrace.Cursor octalCode origin s 0x1f4c) :
    ∃ t, ToolsTrace.Cursor octalCode origin t 0x1f4e ∧
      gpr t = setReg (gpr s) 2 ((dword s 2 ^^^ dword s 2).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1f4e
    (xor_r32_r32_effect_step 0x100001f4c 0xd2 (by decide))
    (xor_r32_r32_effect_exact 0x100001f4c 0xd2 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.flags,.rip]; simp; exact ne) rfl

theorem at1f4e (h : ToolsTrace.Cursor octalCode origin s 0x1f4e) :
    ∃ t, ToolsTrace.Cursor octalCode origin t 0x1f50 ∧
      gpr t = gpr s ∧
      cond t 4 = ((octet s 1) == 0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1f50
    (test_r8_r8_effect_step 0x100001f4e 0xc9 (by decide) (by decide) (by decide))
    (test_r8_r8_effect_exact 0x100001f4e 0xc9 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have z : (CoreTransfer.status t).ZF = (((octet s 1) &&& (octet s 1)) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,z,BitVec.and_self]

theorem at1f50 [DataModel σ] (h : ToolsTrace.Cursor octalCode origin s 0x1f50) :
    ∃ t, ToolsTrace.Cursor octalCode origin t (if cond s 4 then 0x1f86 else 0x1f52) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 4 then 0x1f86 else 0x1f52)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001f50) (jcc_rel8_effect_step 0x100001f50 4 0x34) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001f50) (jcc_rel8_effect_exact 0x100001f50 4 0x34) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x1f86 else pcAt 0x1f52) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem at1f52 (h : ToolsTrace.Cursor octalCode origin s 0x1f52) :
    ∃ t, ToolsTrace.Cursor octalCode origin t 0x1f59 ∧
      gpr t = setReg (gpr s) 0 (0x100030211) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1f59
    (lea_r64_effect_step 0x100001f52 0x48 (by decide) 0 (.rip 0x2e2b8) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100001f52 0x48 (by decide) 0 (.rip 0x2e2b8) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem at1f59 (h : ToolsTrace.Cursor octalCode origin s 0x1f59) :
    ∃ t, ToolsTrace.Cursor octalCode origin t 0x1f60 ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1f60
    (nop_m_effect_step 0x100001f59 [] (by decide) (by decide) (.base 0 (.d32 0x0)) (by decide) (by decide) (by decide))
    (nop_m_effect_exact 0x100001f59 [] (by decide) (by decide) (.base 0 (.d32 0x0)) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem at1f60 (h : ToolsTrace.Cursor octalCode origin s 0x1f60) :
    ∃ t, ToolsTrace.Cursor octalCode origin t 0x1f63 ∧
      gpr t = setReg (gpr s) 6 (((gpr s 1 + (-0x38#64)).setWidth 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1f63
    (lea_r32_effect_step 0x100001f60 6 (.base 1 (.d8 0xc8)) (by decide) (by decide) (by decide))
    (lea_r32_effect_exact 0x100001f60 6 (.base 1 (.d8 0xc8)) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem at1f63 (h : ToolsTrace.Cursor octalCode origin s 0x1f63) :
    ∃ t, ToolsTrace.Cursor octalCode origin t 0x1f67 ∧
      gpr t = gpr s ∧
      cond t 6 = decide ((octet s 6).toNat ≤ 0xf7) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1f67
    (cmp_r8_imm8_rex_effect_step 0x100001f63 0x40 0xfe 0xf7 (by decide) (by decide) (by decide))
    (cmp_r8_imm8_rex_effect_exact 0x100001f63 0x40 0xfe 0xf7 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (octet s 6) 0xf7 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_6,f,Refine.cmpSpec_CF,cmpSpec_ZF,Refine.toNat_lt_or_beq]
    rfl

theorem at1f67 [DataModel σ] (h : ToolsTrace.Cursor octalCode origin s 0x1f67) :
    ∃ t, ToolsTrace.Cursor octalCode origin t (if cond s 6 then 0x2009 else 0x1f6d) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 6 then 0x2009 else 0x1f6d)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001f67) (jcc_rel32_effect_step 0x100001f67 6 0x9c) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001f67) (jcc_rel32_effect_exact 0x100001f67 6 0x9c) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 6 then pcAt 0x2009 else pcAt 0x1f6d) = _; cases cond s 6 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem at1f6d (h : ToolsTrace.Cursor octalCode origin s 0x1f6d) :
    ∃ t, ToolsTrace.Cursor octalCode origin t 0x1f70 ∧
      gpr t = setReg (gpr s) 1 (mergeGPR 8 (octet s 1 + 208) (gpr s 1)) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1f70
    (add_r8_imm8_effect_step 0x100001f6d 0xc1 0xd0 (by decide) (by decide) (by decide))
    (add_r8_imm8_effect_exact 0x100001f6d 0xc1 0xd0 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl

theorem at1f70 (h : ToolsTrace.Cursor octalCode origin s 0x1f70) :
    ∃ t, ToolsTrace.Cursor octalCode origin t 0x1f73 ∧
      gpr t = setReg (gpr s) 1 (((octet s 1).setWidth 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1f73
    (movzx_r32_r8_effect_step 0x100001f70 0xc9 (by decide) (by decide))
    (movzx_r32_r8_effect_exact 0x100001f70 0xc9 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem at1f73 (h : ToolsTrace.Cursor octalCode origin s 0x1f73) :
    ∃ t, ToolsTrace.Cursor octalCode origin t 0x1f76 ∧
      gpr t = setReg (gpr s) 2 (((gpr s 1 + (gpr s 2 <<< 3) + 0).setWidth 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1f76
    (lea_r32_effect_step 0x100001f73 2 (.sib 1 (some 2) 3 .none) (by decide) (by decide) (by decide))
    (lea_r32_effect_exact 0x100001f73 2 (.sib 1 (some 2) 3 .none) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem at1f76 [DataModel σ] (h : ToolsTrace.Cursor octalCode origin s 0x1f76) (rd : DataReadable s (gpr s 0 + 0) 1) :
    ∃ t, ToolsTrace.Cursor octalCode origin t 0x1f79 ∧
      gpr t = setReg (gpr s) 1 ((memLoad s.external (gpr s 0 + 0) 8).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1f79
    (movzx_r32_m8_effect_step_data 0x100001f76 1 (.base 0 .none) (by decide) (by decide) (by decide))
    (movzx_r32_m8_effect_exact_data 0x100001f76 1 (.base 0 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem at1f79 (h : ToolsTrace.Cursor octalCode origin s 0x1f79) :
    ∃ t, ToolsTrace.Cursor octalCode origin t 0x1f7c ∧
      gpr t = setReg (gpr s) 0 (gpr s 0 + 1) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1f7c
    (inc_r64_effect_step 0x100001f79 0x48 0xc0 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x100001f79 0x48 0xc0 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem at1f7c (h : ToolsTrace.Cursor octalCode origin s 0x1f7c) :
    ∃ t, ToolsTrace.Cursor octalCode origin t 0x1f7e ∧
      gpr t = gpr s ∧
      cond t 5 = !((octet s 1) == 0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1f7e
    (test_r8_r8_effect_step 0x100001f7c 0xc9 (by decide) (by decide) (by decide))
    (test_r8_r8_effect_exact 0x100001f7c 0xc9 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have z : (CoreTransfer.status t).ZF = (((octet s 1) &&& (octet s 1)) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_5,z,BitVec.and_self]

theorem at1f7e [DataModel σ] (h : ToolsTrace.Cursor octalCode origin s 0x1f7e) :
    ∃ t, ToolsTrace.Cursor octalCode origin t (if cond s 5 then 0x1f60 else 0x1f80) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 5 then 0x1f60 else 0x1f80)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001f7e) (jcc_rel8_effect_step 0x100001f7e 5 0xe0) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001f7e) (jcc_rel8_effect_exact 0x100001f7e 5 0xe0) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0x1f60 else pcAt 0x1f80) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem at1f80 (h : ToolsTrace.Cursor octalCode origin s 0x1f80) :
    ∃ t, ToolsTrace.Cursor octalCode origin t 0x1f86 ∧
      gpr t = setReg (gpr s) 2 ((dword s 2 &&& 511).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1f86
    (and_r32_imm32_effect_step 0x100001f80 0xe2 0x1ff (by decide) (by decide))
    (and_r32_imm32_effect_exact 0x100001f80 0xe2 0x1ff (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.flags,.rip]; simp; exact ne) rfl

theorem at1f86 (h : ToolsTrace.Cursor octalCode origin s 0x1f86) :
    ∃ t, ToolsTrace.Cursor octalCode origin t 0x1f8d ∧
      gpr t = setReg (gpr s) 6 (0x10002c0d0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1f8d
    (lea_r64_effect_step 0x100001f86 0x48 (by decide) 6 (.rip 0x2a143) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100001f86 0x48 (by decide) 6 (.rip 0x2a143) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem at1f8d (h : ToolsTrace.Cursor octalCode origin s 0x1f8d) :
    ∃ t, ToolsTrace.Cursor octalCode origin t 0x1f92 ∧
      gpr t = setReg (gpr s) 7 (0xa) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1f92
    (mov_r32_imm32_effect_step 0x100001f8d 0xbf (by decide) 0xa)
    (mov_r32_imm32_effect_exact 0x100001f8d 0xbf (by decide) 0xa)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem call1f92 [DataModel σ] [StackModel σ] (h : Binary.Site octalCode s 0x1f92)
    (room : DataWritable s (pushAddr s) 8) : ∃ t, ToolsTrace.Pushed s t 0x2250 (pcAt 0x1f97) :=
  ToolsTrace.direct h room 0x2250 0x1f97 0x2b9 rfl rfl rfl rfl (by decide)

end JobChannel.HTTPS.Agent.WorkChmod
