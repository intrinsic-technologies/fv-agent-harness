import Harness.Proofs.ProcessToolsLength

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 1500000

namespace JobChannel.HTTPS.Agent.ProcessTools.Installer.Compare
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open ToolsShared ToolsArgs
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {origin s t : CPU}

theorem atfc1 (h : ToolsTrace.Cursor strncmpCode origin s 0xfc1) :
    ∃ t, ToolsTrace.Cursor strncmpCode origin t 0xfc4 ∧
      gpr t = setReg (gpr s) 5 (gpr s 4) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xfc4
    (mov_r64_r64_effect_step 0x100000fc1 0x48 0xe5 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100000fc1 0x48 0xe5 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 5) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 5,.rip]; simp; exact ne) rfl

theorem atfc4 (h : ToolsTrace.Cursor strncmpCode origin s 0xfc4) :
    ∃ t, ToolsTrace.Cursor strncmpCode origin t 0xfc7 ∧
      gpr t = gpr s ∧
      cond t 4 = (gpr s 2 == 0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xfc7
    (test_r64_r64_effect_step 0x100000fc4 0x48 0xd2 (by decide) (by decide))
    (test_r64_r64_effect_exact 0x100000fc4 0x48 0xd2 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((gpr s 2 &&& gpr s 2) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,f,BitVec.and_self]

theorem atfc7 (h : ToolsTrace.Cursor strncmpCode origin s 0xfc7) :
    ∃ t, ToolsTrace.Cursor strncmpCode origin t (if cond s 4 then 0x1002 else 0xfc9) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 4 then 0x1002 else 0xfc9)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000fc7) (jcc_rel8_effect_step 0x100000fc7 4 0x39) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000fc7) (jcc_rel8_effect_exact 0x100000fc7 4 0x39) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x1002 else pcAt 0xfc9) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem atfc9 (h : ToolsTrace.Cursor strncmpCode origin s 0xfc9) :
    ∃ t, ToolsTrace.Cursor strncmpCode origin t 0xfcb ∧
      gpr t = setReg (gpr s) 1 ((dword s 1 ^^^ dword s 1).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xfcb
    (xor_r32_r32_effect_step 0x100000fc9 0xc9 (by decide))
    (xor_r32_r32_effect_exact 0x100000fc9 0xc9 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl

theorem atfcb (h : ToolsTrace.Cursor strncmpCode origin s 0xfcb) :
    ∃ t, ToolsTrace.Cursor strncmpCode origin t 0xfd0 ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xfd0
    (nop_m_effect_step 0x100000fcb [] (by decide) (by decide) (.sib 0 (some 0) 0 (.d8 0x0)) (by decide) (by decide) (by decide))
    (nop_m_effect_exact 0x100000fcb [] (by decide) (by decide) (.sib 0 (some 0) 0 (.d8 0x0)) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem atfd0 (h : ToolsTrace.Cursor strncmpCode origin s 0xfd0) :
    ∃ t, ToolsTrace.Cursor strncmpCode origin t 0xfd3 ∧
      gpr t = setReg (gpr s) 8 ((dword s 0).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xfd3
    (mov_r32_r32_rex_effect_step 0x100000fd0 0x41 0xc0 (by decide) (by decide))
    (mov_r32_r32_rex_effect_exact 0x100000fd0 0x41 0xc0 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 8) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 8,.rip]; simp; exact ne) rfl

theorem atfd3 (h : ToolsTrace.Cursor strncmpCode origin s 0xfd3)
    (rd : DataReadable s (gpr s 7 + (gpr s 1 <<< 0) + 0) 1) :
    ∃ t, ToolsTrace.Cursor strncmpCode origin t 0xfd8 ∧
      gpr t = setReg (gpr s) 9 ((memLoad s.external (gpr s 7 + (gpr s 1 <<< 0) + 0) 8).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xfd8
    (movzx_r32_m8_rex_effect_step_data 0x100000fd3 0x44 (by decide) 1 (.sib 7 (some 1) 0 .none) (by decide) (by decide) (by decide))
    (movzx_r32_m8_rex_effect_exact_data 0x100000fd3 0x44 (by decide) 1 (.sib 7 (some 1) 0 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 9) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 9,.rip]; simp; exact ne) rfl

theorem atfd8 (h : ToolsTrace.Cursor strncmpCode origin s 0xfd8)
    (rd : DataReadable s (gpr s 6 + (gpr s 1 <<< 0) + 0) 1) :
    ∃ t, ToolsTrace.Cursor strncmpCode origin t 0xfdd ∧
      gpr t = setReg (gpr s) 10 ((memLoad s.external (gpr s 6 + (gpr s 1 <<< 0) + 0) 8).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xfdd
    (movzx_r32_m8_rex_effect_step_data 0x100000fd8 0x44 (by decide) 2 (.sib 6 (some 1) 0 .none) (by decide) (by decide) (by decide))
    (movzx_r32_m8_rex_effect_exact_data 0x100000fd8 0x44 (by decide) 2 (.sib 6 (some 1) 0 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 10) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 10,.rip]; simp; exact ne) rfl

theorem atfdd (h : ToolsTrace.Cursor strncmpCode origin s 0xfdd) :
    ∃ t, ToolsTrace.Cursor strncmpCode origin t 0xfe0 ∧
      gpr t = setReg (gpr s) 0 ((dword s 9).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xfe0
    (mov_r32_r32_rex_effect_step 0x100000fdd 0x44 0xc8 (by decide) (by decide))
    (mov_r32_r32_rex_effect_exact 0x100000fdd 0x44 0xc8 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem atfe0 (h : ToolsTrace.Cursor strncmpCode origin s 0xfe0) :
    ∃ t, ToolsTrace.Cursor strncmpCode origin t 0xfe3 ∧
      gpr t = setReg (gpr s) 0 ((dword s 0 - dword s 10).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xfe3
    (sub_r32_r32_rex_effect_step 0x100000fe0 0x44 0xd0 (by decide) (by decide))
    (sub_r32_r32_rex_effect_exact 0x100000fe0 0x44 0xd0 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem atfe3 (h : ToolsTrace.Cursor strncmpCode origin s 0xfe3) :
    ∃ t, ToolsTrace.Cursor strncmpCode origin t 0xfe6 ∧
      gpr t = gpr s ∧
      cond t 4 = (octet s 9 == octet s 10) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xfe6
    (cmp_r8_r8_rex_effect_step 0x100000fe3 0x45 0xd1 (by decide) (by decide))
    (cmp_r8_r8_rex_effect_exact 0x100000fe3 0x45 0xd1 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (octet s 9) (octet s 10) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF]

theorem atfe6 (h : ToolsTrace.Cursor strncmpCode origin s 0xfe6) :
    ∃ t, ToolsTrace.Cursor strncmpCode origin t 0xfea ∧
      gpr t = setReg (gpr s) 10 (mergeGPR 8 (if cond s 4 then 1 else 0) (gpr s 10)) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xfea
    (X86Proofs.Lift.StepEffect.atFlags fun c => (setcc_r8_rex_effect_step 0x100000fe6 4 0x41 (by decide) 0xc2 (by decide) c))
    (X86Proofs.Lift.StepExact.atFlags fun c => (setcc_r8_rex_effect_exact 0x100000fe6 4 0x41 (by decide) 0xc2 (by decide) c))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 10) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 10,.rip]; simp; exact ne) rfl

theorem atfea (h : ToolsTrace.Cursor strncmpCode origin s 0xfea) :
    ∃ t, ToolsTrace.Cursor strncmpCode origin t 0xfed ∧
      gpr t = gpr s ∧
      cond t 5 = !(dword s 9 == 0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xfed
    (test_r32_r32_rex_effect_step 0x100000fea 0x45 0xc9 (by decide) (by decide))
    (test_r32_r32_rex_effect_exact 0x100000fea 0x45 0xc9 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((dword s 9 &&& dword s 9) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_5,f,BitVec.and_self]

theorem atfed (h : ToolsTrace.Cursor strncmpCode origin s 0xfed) :
    ∃ t, ToolsTrace.Cursor strncmpCode origin t 0xff1 ∧
      gpr t = setReg (gpr s) 9 (mergeGPR 8 (if cond s 5 then 1 else 0) (gpr s 9)) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xff1
    (X86Proofs.Lift.StepEffect.atFlags fun c => (setcc_r8_rex_effect_step 0x100000fed 5 0x41 (by decide) 0xc1 (by decide) c))
    (X86Proofs.Lift.StepExact.atFlags fun c => (setcc_r8_rex_effect_exact 0x100000fed 5 0x41 (by decide) 0xc1 (by decide) c))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 9) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 9,.rip]; simp; exact ne) rfl

theorem atff1 (h : ToolsTrace.Cursor strncmpCode origin s 0xff1) :
    ∃ t, ToolsTrace.Cursor strncmpCode origin t 0xff4 ∧
      gpr t = gpr s ∧
      cond t 4 = ((octet s 9 &&& octet s 10) == 0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xff4
    (test_r8_r8_rex_effect_step 0x100000ff1 0x45 0xd1 (by decide) (by decide))
    (test_r8_r8_rex_effect_exact 0x100000ff1 0x45 0xd1 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((octet s 9 &&& octet s 10) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,f]

theorem atff4 (h : ToolsTrace.Cursor strncmpCode origin s 0xff4) :
    ∃ t, ToolsTrace.Cursor strncmpCode origin t 0xff8 ∧
      gpr t = setReg (gpr s) 0 ((if cond s 5 then dword s 8 else dword s 0).setWidth 64) ∧
      cond t 4 = cond s 4 := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xff8
    (X86Proofs.Lift.StepEffect.atFlags fun c => (cmov_r32_r32_rex_effect_step 0x100000ff4 5 0x41 (by decide) 0xc0 (by decide) c))
    (X86Proofs.Lift.StepExact.atFlags fun c => (cmov_r32_r32_rex_effect_exact 0x100000ff4 5 0x41 (by decide) 0xc0 (by decide) c))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · refine written (t := t) (s := s) (d := 0) e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl
  · have f : CoreTransfer.status t = CoreTransfer.status s :=
      e.agrees.agree .flags (by change _ ∉ [Component.reg 0,.rip]; decide) rfl
    rw [CoreTransfer.cond,CoreTransfer.cond,f]

theorem atff8 (h : ToolsTrace.Cursor strncmpCode origin s 0xff8) :
    ∃ t, ToolsTrace.Cursor strncmpCode origin t (if cond s 4 then 0x1004 else 0xffa) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 4 then 0x1004 else 0xffa)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000ff8) (jcc_rel8_effect_step 0x100000ff8 4 0xa) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000ff8) (jcc_rel8_effect_exact 0x100000ff8 4 0xa) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x1004 else pcAt 0xffa) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem atffa (h : ToolsTrace.Cursor strncmpCode origin s 0xffa) :
    ∃ t, ToolsTrace.Cursor strncmpCode origin t 0xffd ∧
      gpr t = setReg (gpr s) 1 (gpr s 1 + 1) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xffd
    (inc_r64_effect_step 0x100000ffa 0x48 0xc1 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x100000ffa 0x48 0xc1 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl

theorem atffd (h : ToolsTrace.Cursor strncmpCode origin s 0xffd) :
    ∃ t, ToolsTrace.Cursor strncmpCode origin t 0x1000 ∧
      gpr t = gpr s ∧
      cond t 5 = !(gpr s 2 == gpr s 1) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1000
    (cmp_r64_r64_effect_step 0x100000ffd 0x48 0xca (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x100000ffd 0x48 0xca (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (gpr s 2) (gpr s 1) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

theorem at1000 (h : ToolsTrace.Cursor strncmpCode origin s 0x1000) :
    ∃ t, ToolsTrace.Cursor strncmpCode origin t (if cond s 5 then 0xfd0 else 0x1002) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 5 then 0xfd0 else 0x1002)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001000) (jcc_rel8_effect_step 0x100001000 5 0xce) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001000) (jcc_rel8_effect_exact 0x100001000 5 0xce) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0xfd0 else pcAt 0x1002) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem at1002 (h : ToolsTrace.Cursor strncmpCode origin s 0x1002) :
    ∃ t, ToolsTrace.Cursor strncmpCode origin t 0x1004 ∧
      gpr t = setReg (gpr s) 0 ((dword s 0 ^^^ dword s 0).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1004
    (xor_r32_r32_effect_step 0x100001002 0xc0 (by decide))
    (xor_r32_r32_effect_exact 0x100001002 0xc0 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

end JobChannel.HTTPS.Agent.ProcessTools.Installer.Compare
