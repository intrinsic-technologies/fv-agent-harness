import Harness.Proofs.HighResponseFrame
import Harness.Proofs.ProcessService.HighHistoryFrame

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

namespace JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked.ProjectItem
open Transport
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open _root_.JobChannel.Harness

variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u origin : X86.State σ}

theorem step39b3 [DataModel σ] (h : CertCursor itemCode origin s 0x39b3) (rd : DataReadable s (gpr s 5 + (-48#64)) 4) :
    ∃ t, CertCursor itemCode origin t 0x39b6 ∧
      gpr t = setReg (gpr s) 7 ((memLoad s.external (gpr s 5 + (-48#64)) 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x39b6
    (mov_r32_m32_low_effect_step_data 0x1000039b3 7 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))
    (mov_r32_m32_low_effect_exact_data 0x1000039b3 7 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem step39b6 (h : CertCursor itemCode origin s 0x39b6) :
    ∃ t, CertCursor itemCode origin t 0x39bd ∧
      gpr t = setReg (gpr s) 6 ((gpr s 5 + (-224#64))) := by
  obtain ⟨t,go,e⟩ := certExec h 0x39bd
    (lea_r64_effect_step 0x1000039b6 0x48 (by decide) 6 (.base 5 (.d32 0xffffff20)) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x1000039b6 0x48 (by decide) 6 (.base 5 (.d32 0xffffff20)) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem step39bd [DataModel σ] [StackModel σ] (h : Binary.Site itemCode s 0x39bd)
    (w : DataWritable s (pushAddr s) 8) : ∃ t, Pushed s t 0x43fb (pcAt 0x39c2) ∧ CertStep s t :=
  Checked.direct h w 0x43fb 0x39c2 0xa39 rfl rfl rfl rfl (by decide)

theorem step39c2 (h : CertCursor itemCode origin s 0x39c2) :
    ∃ t, CertCursor itemCode origin t 0x39c4 ∧
      gpr t = gpr s ∧
      cond t 4 = (dword s 0 == 0) := by
  obtain ⟨t,go,e⟩ := certExec h 0x39c4
    (test_r32_r32_effect_step 0x1000039c2 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x1000039c2 0xc0 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((dword s 0 &&& dword s 0) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,f,BitVec.and_self]

theorem step39c4 [DataModel σ] (h : CertCursor itemCode origin s 0x39c4) :
    ∃ t, CertCursor itemCode origin t (if cond s 4 then 0x3fa9 else 0x39ca) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 4 then 0x3fa9 else 0x39ca)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000039c4)
      (jcc_rel32_effect_step 0x1000039c4 4 0x5df) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000039c4)
      (jcc_rel32_effect_exact 0x1000039c4 4 0x5df) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x3fa9 else pcAt 0x39ca) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem step39ca (h : CertCursor itemCode origin s 0x39ca) :
    ∃ t, CertCursor itemCode origin t 0x39cd ∧
      gpr t = setReg (gpr s) 13 ((dword s 0).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x39cd
    (mov_r32_r32_rex_effect_step 0x1000039ca 0x41 0xc5 (by decide) (by decide))
    (mov_r32_r32_rex_effect_exact 0x1000039ca 0x41 0xc5 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 13) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 13,.rip]; simp; exact ne) rfl

theorem step39cd [DataModel σ] (h : CertCursor itemCode origin s 0x39cd) (rd : DataReadable s (gpr s 5 + (-224#64)) 4) :
    ∃ t, CertCursor itemCode origin t 0x39d3 ∧
      gpr t = setReg (gpr s) 0 ((memLoad s.external (gpr s 5 + (-224#64)) 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x39d3
    (mov_r32_m32_low_effect_step_data 0x1000039cd 0 (.base 5 (.d32 0xffffff20)) (by decide) (by decide) (by decide))
    (mov_r32_m32_low_effect_exact_data 0x1000039cd 0 (.base 5 (.d32 0xffffff20)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem step39d3 (h : CertCursor itemCode origin s 0x39d3) :
    ∃ t, CertCursor itemCode origin t 0x39d6 ∧
      gpr t = gpr s ∧
      cond t 4 = (gpr s 0 == 0) := by
  obtain ⟨t,go,e⟩ := certExec h 0x39d6
    (test_r64_r64_effect_step 0x1000039d3 0x48 0xc0 (by decide) (by decide))
    (test_r64_r64_effect_exact 0x1000039d3 0x48 0xc0 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((gpr s 0 &&& gpr s 0) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,f,BitVec.and_self]

theorem step39d6 [DataModel σ] (h : CertCursor itemCode origin s 0x39d6) :
    ∃ t, CertCursor itemCode origin t (if cond s 4 then 0x3a0a else 0x39d8) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 4 then 0x3a0a else 0x39d8)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000039d6)
      (jcc_rel8_effect_step 0x1000039d6 4 0x32) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000039d6)
      (jcc_rel8_effect_exact 0x1000039d6 4 0x32) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x3a0a else pcAt 0x39d8) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem step39d8 (h : CertCursor itemCode origin s 0x39d8) :
    ∃ t, CertCursor itemCode origin t 0x39dc ∧
      gpr t = setReg (gpr s) 0 ((gpr s 0 + (gpr s 0 <<< (2 : Nat)) + 0)) := by
  obtain ⟨t,go,e⟩ := certExec h 0x39dc
    (lea_r64_effect_step 0x1000039d8 0x48 (by decide) 0 (.sib 0 (some 0) 2 .none) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x1000039d8 0x48 (by decide) 0 (.sib 0 (some 0) 2 .none) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem step39dc [DataModel σ] (h : CertCursor itemCode origin s 0x39dc) (rd : DataReadable s (gpr s 12 + (gpr s 0 <<< (2 : Nat)) + 0) 4) :
    ∃ t, CertCursor itemCode origin t 0x39e1 ∧
      gpr t = gpr s ∧
      cond t 5 = !(memLoad s.external (gpr s 12 + (gpr s 0 <<< (2 : Nat)) + 0) 32 == (0x3 : BitVec 32)) := by
  obtain ⟨t,go,e⟩ := certExec h 0x39e1
    (cmp_m32_imm8_rex_effect_step_data 0x1000039dc 0x41 (by decide) (.sib 12 (some 0) 2 .none) (by decide) (by decide) (by decide) 0x3)
    (cmp_m32_imm8_rex_effect_exact_data 0x1000039dc 0x41 (by decide) (.sib 12 (some 0) 2 .none) (by decide) (by decide) (by decide) 0x3)
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (memLoad s.external (gpr s 12 + (gpr s 0 <<< (2 : Nat)) + 0) 32) ((0x3 : BitVec 32)) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

theorem step39e1 [DataModel σ] (h : CertCursor itemCode origin s 0x39e1) :
    ∃ t, CertCursor itemCode origin t (if cond s 5 then 0x3fa9 else 0x39e7) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 5 then 0x3fa9 else 0x39e7)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000039e1)
      (jcc_rel32_effect_step 0x1000039e1 5 0x5c2) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000039e1)
      (jcc_rel32_effect_exact 0x1000039e1 5 0x5c2) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0x3fa9 else pcAt 0x39e7) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem step39e7 [DataModel σ] (h : CertCursor itemCode origin s 0x39e7) (rd : DataReadable s (gpr s 12 + (gpr s 0 <<< (2 : Nat)) + 0xc) 4) :
    ∃ t, CertCursor itemCode origin t 0x39ec ∧
      gpr t = setReg (gpr s) 7 ((memLoad s.external (gpr s 12 + (gpr s 0 <<< (2 : Nat)) + 0xc) 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x39ec
    (mov_r32_m32_effect_step_data 0x1000039e7 0x41 (by decide) 7 (.sib 12 (some 0) 2 (.d8 0xc)) (by decide) (by decide) (by decide))
    (mov_r32_m32_effect_exact_data 0x1000039e7 0x41 (by decide) 7 (.sib 12 (some 0) 2 (.d8 0xc)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem step39ec (h : CertCursor itemCode origin s 0x39ec) :
    ∃ t, CertCursor itemCode origin t 0x39f3 ∧
      gpr t = setReg (gpr s) 0 (0x1009e7770) := by
  obtain ⟨t,go,e⟩ := certExec h 0x39f3
    (lea_r64_effect_step 0x1000039ec 0x48 (by decide) 0 (.rip 0x9e3d7d) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x1000039ec 0x48 (by decide) 0 (.rip 0x9e3d7d) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem step39f3 (h : CertCursor itemCode origin s 0x39f3) :
    ∃ t, CertCursor itemCode origin t 0x39f6 ∧
      gpr t = setReg (gpr s) 7 (gpr s 7 + gpr s 0) := by
  obtain ⟨t,go,e⟩ := certExec h 0x39f6
    (add_r64_r64_effect_step 0x1000039f3 0x48 0xc7 (by decide) (by decide))
    (add_r64_r64_effect_exact 0x1000039f3 0x48 0xc7 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.flags,.rip]; simp; exact ne) rfl

theorem step39f6 (h : CertCursor itemCode origin s 0x39f6) :
    ∃ t, CertCursor itemCode origin t 0x39fd ∧
      gpr t = setReg (gpr s) 6 (0x10002700c) := by
  obtain ⟨t,go,e⟩ := certExec h 0x39fd
    (lea_r64_effect_step 0x1000039f6 0x48 (by decide) 6 (.rip 0x2360f) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x1000039f6 0x48 (by decide) 6 (.rip 0x2360f) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem step39fd [DataModel σ] [StackModel σ] (h : Binary.Site itemCode s 0x39fd)
    (w : DataWritable s (pushAddr s) 8) : ∃ t, Pushed s t 0xe0 (pcAt 0x3a02) ∧ CertStep s t :=
  Checked.direct h w 0xe0 0x3a02 0xffffc6de rfl rfl rfl rfl (by decide)

theorem step3a02 (h : CertCursor itemCode origin s 0x3a02) :
    ∃ t, CertCursor itemCode origin t 0x3a04 ∧
      gpr t = gpr s ∧
      cond t 5 = !(dword s 0 == 0) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3a04
    (test_r32_r32_effect_step 0x100003a02 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x100003a02 0xc0 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((dword s 0 &&& dword s 0) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_5,f,BitVec.and_self]

theorem step3a04 [DataModel σ] (h : CertCursor itemCode origin s 0x3a04) :
    ∃ t, CertCursor itemCode origin t (if cond s 5 then 0x3fa9 else 0x3a0a) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 5 then 0x3fa9 else 0x3a0a)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100003a04)
      (jcc_rel32_effect_step 0x100003a04 5 0x59f) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100003a04)
      (jcc_rel32_effect_exact 0x100003a04 5 0x59f) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0x3fa9 else pcAt 0x3a0a) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem step3a0a [DataModel σ] (h : CertCursor itemCode origin s 0x3a0a) (rd : DataReadable s (gpr s 5 + (-204#64)) 4) :
    ∃ t, CertCursor itemCode origin t 0x3a10 ∧
      gpr t = setReg (gpr s) 7 ((memLoad s.external (gpr s 5 + (-204#64)) 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3a10
    (mov_r32_m32_low_effect_step_data 0x100003a0a 7 (.base 5 (.d32 0xffffff34)) (by decide) (by decide) (by decide))
    (mov_r32_m32_low_effect_exact_data 0x100003a0a 7 (.base 5 (.d32 0xffffff34)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem step3a10 [DataModel σ] [StackModel σ] (h : Binary.Site itemCode s 0x3a10)
    (w : DataWritable s (pushAddr s) 8) : ∃ t, Pushed s t 0x45e6 (pcAt 0x3a15) ∧ CertStep s t :=
  Checked.direct h w 0x45e6 0x3a15 0xbd1 rfl rfl rfl rfl (by decide)

theorem step3a15 (h : CertCursor itemCode origin s 0x3a15) :
    ∃ t, CertCursor itemCode origin t 0x3a17 ∧
      gpr t = gpr s ∧
      cond t 4 = (dword s 0 == 0) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3a17
    (test_r32_r32_effect_step 0x100003a15 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x100003a15 0xc0 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((dword s 0 &&& dword s 0) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,f,BitVec.and_self]

theorem step3a17 [DataModel σ] (h : CertCursor itemCode origin s 0x3a17) :
    ∃ t, CertCursor itemCode origin t (if cond s 4 then 0x3fa9 else 0x3a1d) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 4 then 0x3fa9 else 0x3a1d)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100003a17)
      (jcc_rel32_effect_step 0x100003a17 4 0x58c) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100003a17)
      (jcc_rel32_effect_exact 0x100003a17 4 0x58c) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x3fa9 else pcAt 0x3a1d) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem step3a1d [DataModel σ] (h : CertCursor itemCode origin s 0x3a1d) (rd : DataReadable s (gpr s 5 + (-188#64)) 4) :
    ∃ t, CertCursor itemCode origin t 0x3a23 ∧
      gpr t = setReg (gpr s) 0 ((memLoad s.external (gpr s 5 + (-188#64)) 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3a23
    (mov_r32_m32_low_effect_step_data 0x100003a1d 0 (.base 5 (.d32 0xffffff44)) (by decide) (by decide) (by decide))
    (mov_r32_m32_low_effect_exact_data 0x100003a1d 0 (.base 5 (.d32 0xffffff44)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem step3a23 (h : CertCursor itemCode origin s 0x3a23) :
    ∃ t, CertCursor itemCode origin t 0x3a27 ∧
      gpr t = setReg (gpr s) 0 ((gpr s 0 + (gpr s 0 <<< (2 : Nat)) + 0)) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3a27
    (lea_r64_effect_step 0x100003a23 0x48 (by decide) 0 (.sib 0 (some 0) 2 .none) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100003a23 0x48 (by decide) 0 (.sib 0 (some 0) 2 .none) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem step3a27 [DataModel σ] (h : CertCursor itemCode origin s 0x3a27) (rd : DataReadable s (gpr s 12 + (gpr s 0 <<< (2 : Nat)) + 0) 4) :
    ∃ t, CertCursor itemCode origin t 0x3a2c ∧
      gpr t = gpr s ∧
      cond t 5 = !(memLoad s.external (gpr s 12 + (gpr s 0 <<< (2 : Nat)) + 0) 32 == (0x3 : BitVec 32)) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3a2c
    (cmp_m32_imm8_rex_effect_step_data 0x100003a27 0x41 (by decide) (.sib 12 (some 0) 2 .none) (by decide) (by decide) (by decide) 0x3)
    (cmp_m32_imm8_rex_effect_exact_data 0x100003a27 0x41 (by decide) (.sib 12 (some 0) 2 .none) (by decide) (by decide) (by decide) 0x3)
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (memLoad s.external (gpr s 12 + (gpr s 0 <<< (2 : Nat)) + 0) 32) ((0x3 : BitVec 32)) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

theorem step3a2c [DataModel σ] (h : CertCursor itemCode origin s 0x3a2c) :
    ∃ t, CertCursor itemCode origin t (if cond s 5 then 0x3fa9 else 0x3a32) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 5 then 0x3fa9 else 0x3a32)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100003a2c)
      (jcc_rel32_effect_step 0x100003a2c 5 0x577) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100003a2c)
      (jcc_rel32_effect_exact 0x100003a2c 5 0x577) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0x3fa9 else pcAt 0x3a32) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem step3a32 (h : CertCursor itemCode origin s 0x3a32) :
    ∃ t, CertCursor itemCode origin t 0x3a35 ∧
      gpr t = setReg (gpr s) 14 ((dword s 13).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3a35
    (mov_r32_r32_rex_effect_step 0x100003a32 0x45 0xee (by decide) (by decide))
    (mov_r32_r32_rex_effect_exact 0x100003a32 0x45 0xee (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 14) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 14,.rip]; simp; exact ne) rfl

theorem step3a35 (h : CertCursor itemCode origin s 0x3a35) :
    ∃ t, CertCursor itemCode origin t 0x3a3c ∧
      gpr t = setReg (gpr s) 14 ((dword s 14 &&& 0xfffffdde).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3a3c
    (and_r32_imm32_rex_effect_step 0x100003a35 0x41 0xe6 0xfffffdde (by decide) (by decide) (by decide))
    (and_r32_imm32_rex_effect_exact 0x100003a35 0x41 0xe6 0xfffffdde (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 14) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 14,.flags,.rip]; simp; exact ne) rfl

theorem step3a3c [DataModel σ] (h : CertCursor itemCode origin s 0x3a3c) (rd : DataReadable s (gpr s 12 + (gpr s 0 <<< (2 : Nat)) + 0xc) 4) :
    ∃ t, CertCursor itemCode origin t 0x3a41 ∧
      gpr t = setReg (gpr s) 7 ((memLoad s.external (gpr s 12 + (gpr s 0 <<< (2 : Nat)) + 0xc) 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3a41
    (mov_r32_m32_effect_step_data 0x100003a3c 0x41 (by decide) 7 (.sib 12 (some 0) 2 (.d8 0xc)) (by decide) (by decide) (by decide))
    (mov_r32_m32_effect_exact_data 0x100003a3c 0x41 (by decide) 7 (.sib 12 (some 0) 2 (.d8 0xc)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem step3a41 (h : CertCursor itemCode origin s 0x3a41) :
    ∃ t, CertCursor itemCode origin t 0x3a48 ∧
      gpr t = setReg (gpr s) 0 (0x1009e7770) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3a48
    (lea_r64_effect_step 0x100003a41 0x48 (by decide) 0 (.rip 0x9e3d28) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100003a41 0x48 (by decide) 0 (.rip 0x9e3d28) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem step3a48 (h : CertCursor itemCode origin s 0x3a48) :
    ∃ t, CertCursor itemCode origin t 0x3a4b ∧
      gpr t = setReg (gpr s) 7 (gpr s 7 + gpr s 0) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3a4b
    (add_r64_r64_effect_step 0x100003a48 0x48 0xc7 (by decide) (by decide))
    (add_r64_r64_effect_exact 0x100003a48 0x48 0xc7 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.flags,.rip]; simp; exact ne) rfl

theorem step3a4b (h : CertCursor itemCode origin s 0x3a4b) :
    ∃ t, CertCursor itemCode origin t 0x3a52 ∧
      gpr t = setReg (gpr s) 6 (0x100027778) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3a52
    (lea_r64_effect_step 0x100003a4b 0x48 (by decide) 6 (.rip 0x23d26) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100003a4b 0x48 (by decide) 6 (.rip 0x23d26) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem step3a52 [DataModel σ] [StackModel σ] (h : Binary.Site itemCode s 0x3a52)
    (w : DataWritable s (pushAddr s) 8) : ∃ t, Pushed s t 0xe0 (pcAt 0x3a57) ∧ CertStep s t :=
  Checked.direct h w 0xe0 0x3a57 0xffffc689 rfl rfl rfl rfl (by decide)

theorem step3a57 (h : CertCursor itemCode origin s 0x3a57) :
    ∃ t, CertCursor itemCode origin t 0x3a59 ∧
      gpr t = gpr s ∧
      cond t 4 = (dword s 0 == 0) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3a59
    (test_r32_r32_effect_step 0x100003a57 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x100003a57 0xc0 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((dword s 0 &&& dword s 0) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,f,BitVec.and_self]

theorem step3a59 [DataModel σ] (h : CertCursor itemCode origin s 0x3a59) :
    ∃ t, CertCursor itemCode origin t (if cond s 4 then 0x3b26 else 0x3a5f) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 4 then 0x3b26 else 0x3a5f)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100003a59)
      (jcc_rel32_effect_step 0x100003a59 4 0xc7) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100003a59)
      (jcc_rel32_effect_exact 0x100003a59 4 0xc7) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x3b26 else pcAt 0x3a5f) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem step3a5f [DataModel σ] (h : CertCursor itemCode origin s 0x3a5f) (rd : DataReadable s (gpr s 5 + (-188#64)) 4) :
    ∃ t, CertCursor itemCode origin t 0x3a65 ∧
      gpr t = setReg (gpr s) 0 ((memLoad s.external (gpr s 5 + (-188#64)) 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3a65
    (mov_r32_m32_low_effect_step_data 0x100003a5f 0 (.base 5 (.d32 0xffffff44)) (by decide) (by decide) (by decide))
    (mov_r32_m32_low_effect_exact_data 0x100003a5f 0 (.base 5 (.d32 0xffffff44)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem step3a65 (h : CertCursor itemCode origin s 0x3a65) :
    ∃ t, CertCursor itemCode origin t 0x3a69 ∧
      gpr t = setReg (gpr s) 0 ((gpr s 0 + (gpr s 0 <<< (2 : Nat)) + 0)) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3a69
    (lea_r64_effect_step 0x100003a65 0x48 (by decide) 0 (.sib 0 (some 0) 2 .none) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100003a65 0x48 (by decide) 0 (.sib 0 (some 0) 2 .none) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem step3a69 [DataModel σ] (h : CertCursor itemCode origin s 0x3a69) (rd : DataReadable s (gpr s 12 + (gpr s 0 <<< (2 : Nat)) + 0) 4) :
    ∃ t, CertCursor itemCode origin t 0x3a6e ∧
      gpr t = gpr s ∧
      cond t 5 = !(memLoad s.external (gpr s 12 + (gpr s 0 <<< (2 : Nat)) + 0) 32 == (0x3 : BitVec 32)) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3a6e
    (cmp_m32_imm8_rex_effect_step_data 0x100003a69 0x41 (by decide) (.sib 12 (some 0) 2 .none) (by decide) (by decide) (by decide) 0x3)
    (cmp_m32_imm8_rex_effect_exact_data 0x100003a69 0x41 (by decide) (.sib 12 (some 0) 2 .none) (by decide) (by decide) (by decide) 0x3)
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (memLoad s.external (gpr s 12 + (gpr s 0 <<< (2 : Nat)) + 0) 32) ((0x3 : BitVec 32)) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

theorem step3a6e [DataModel σ] (h : CertCursor itemCode origin s 0x3a6e) :
    ∃ t, CertCursor itemCode origin t (if cond s 5 then 0x3fa9 else 0x3a74) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 5 then 0x3fa9 else 0x3a74)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100003a6e)
      (jcc_rel32_effect_step 0x100003a6e 5 0x535) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100003a6e)
      (jcc_rel32_effect_exact 0x100003a6e 5 0x535) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0x3fa9 else pcAt 0x3a74) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem step3a74 [DataModel σ] (h : CertCursor itemCode origin s 0x3a74) (rd : DataReadable s (gpr s 12 + (gpr s 0 <<< (2 : Nat)) + 0xc) 4) :
    ∃ t, CertCursor itemCode origin t 0x3a79 ∧
      gpr t = setReg (gpr s) 7 ((memLoad s.external (gpr s 12 + (gpr s 0 <<< (2 : Nat)) + 0xc) 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3a79
    (mov_r32_m32_effect_step_data 0x100003a74 0x41 (by decide) 7 (.sib 12 (some 0) 2 (.d8 0xc)) (by decide) (by decide) (by decide))
    (mov_r32_m32_effect_exact_data 0x100003a74 0x41 (by decide) 7 (.sib 12 (some 0) 2 (.d8 0xc)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem step3a79 (h : CertCursor itemCode origin s 0x3a79) :
    ∃ t, CertCursor itemCode origin t 0x3a80 ∧
      gpr t = setReg (gpr s) 0 (0x1009e7770) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3a80
    (lea_r64_effect_step 0x100003a79 0x48 (by decide) 0 (.rip 0x9e3cf0) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100003a79 0x48 (by decide) 0 (.rip 0x9e3cf0) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem step3a80 (h : CertCursor itemCode origin s 0x3a80) :
    ∃ t, CertCursor itemCode origin t 0x3a83 ∧
      gpr t = setReg (gpr s) 7 (gpr s 7 + gpr s 0) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3a83
    (add_r64_r64_effect_step 0x100003a80 0x48 0xc7 (by decide) (by decide))
    (add_r64_r64_effect_exact 0x100003a80 0x48 0xc7 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.flags,.rip]; simp; exact ne) rfl

theorem step3a83 (h : CertCursor itemCode origin s 0x3a83) :
    ∃ t, CertCursor itemCode origin t 0x3a8a ∧
      gpr t = setReg (gpr s) 6 (0x10002752f) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3a8a
    (lea_r64_effect_step 0x100003a83 0x48 (by decide) 6 (.rip 0x23aa5) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100003a83 0x48 (by decide) 6 (.rip 0x23aa5) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem step3a8a [DataModel σ] [StackModel σ] (h : Binary.Site itemCode s 0x3a8a)
    (w : DataWritable s (pushAddr s) 8) : ∃ t, Pushed s t 0xe0 (pcAt 0x3a8f) ∧ CertStep s t :=
  Checked.direct h w 0xe0 0x3a8f 0xffffc651 rfl rfl rfl rfl (by decide)

theorem step3a8f (h : CertCursor itemCode origin s 0x3a8f) :
    ∃ t, CertCursor itemCode origin t 0x3a91 ∧
      gpr t = gpr s ∧
      cond t 4 = (dword s 0 == 0) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3a91
    (test_r32_r32_effect_step 0x100003a8f 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x100003a8f 0xc0 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((dword s 0 &&& dword s 0) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,f,BitVec.and_self]

theorem step3a91 [DataModel σ] (h : CertCursor itemCode origin s 0x3a91) :
    ∃ t, CertCursor itemCode origin t (if cond s 4 then 0x3d91 else 0x3a97) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 4 then 0x3d91 else 0x3a97)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100003a91)
      (jcc_rel32_effect_step 0x100003a91 4 0x2fa) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100003a91)
      (jcc_rel32_effect_exact 0x100003a91 4 0x2fa) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x3d91 else pcAt 0x3a97) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem step3a97 [DataModel σ] (h : CertCursor itemCode origin s 0x3a97) (rd : DataReadable s (gpr s 5 + (-188#64)) 4) :
    ∃ t, CertCursor itemCode origin t 0x3a9d ∧
      gpr t = setReg (gpr s) 0 ((memLoad s.external (gpr s 5 + (-188#64)) 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3a9d
    (mov_r32_m32_low_effect_step_data 0x100003a97 0 (.base 5 (.d32 0xffffff44)) (by decide) (by decide) (by decide))
    (mov_r32_m32_low_effect_exact_data 0x100003a97 0 (.base 5 (.d32 0xffffff44)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem step3a9d (h : CertCursor itemCode origin s 0x3a9d) :
    ∃ t, CertCursor itemCode origin t 0x3aa1 ∧
      gpr t = setReg (gpr s) 0 ((gpr s 0 + (gpr s 0 <<< (2 : Nat)) + 0)) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3aa1
    (lea_r64_effect_step 0x100003a9d 0x48 (by decide) 0 (.sib 0 (some 0) 2 .none) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100003a9d 0x48 (by decide) 0 (.sib 0 (some 0) 2 .none) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem step3aa1 [DataModel σ] (h : CertCursor itemCode origin s 0x3aa1) (rd : DataReadable s (gpr s 12 + (gpr s 0 <<< (2 : Nat)) + 0) 4) :
    ∃ t, CertCursor itemCode origin t 0x3aa6 ∧
      gpr t = gpr s ∧
      cond t 5 = !(memLoad s.external (gpr s 12 + (gpr s 0 <<< (2 : Nat)) + 0) 32 == (0x3 : BitVec 32)) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3aa6
    (cmp_m32_imm8_rex_effect_step_data 0x100003aa1 0x41 (by decide) (.sib 12 (some 0) 2 .none) (by decide) (by decide) (by decide) 0x3)
    (cmp_m32_imm8_rex_effect_exact_data 0x100003aa1 0x41 (by decide) (.sib 12 (some 0) 2 .none) (by decide) (by decide) (by decide) 0x3)
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (memLoad s.external (gpr s 12 + (gpr s 0 <<< (2 : Nat)) + 0) 32) ((0x3 : BitVec 32)) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

theorem step3aa6 [DataModel σ] (h : CertCursor itemCode origin s 0x3aa6) :
    ∃ t, CertCursor itemCode origin t (if cond s 5 then 0x3fa9 else 0x3aac) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 5 then 0x3fa9 else 0x3aac)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100003aa6)
      (jcc_rel32_effect_step 0x100003aa6 5 0x4fd) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100003aa6)
      (jcc_rel32_effect_exact 0x100003aa6 5 0x4fd) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0x3fa9 else pcAt 0x3aac) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem step3aac [DataModel σ] (h : CertCursor itemCode origin s 0x3aac) (rd : DataReadable s (gpr s 12 + (gpr s 0 <<< (2 : Nat)) + 0xc) 4) :
    ∃ t, CertCursor itemCode origin t 0x3ab1 ∧
      gpr t = setReg (gpr s) 7 ((memLoad s.external (gpr s 12 + (gpr s 0 <<< (2 : Nat)) + 0xc) 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3ab1
    (mov_r32_m32_effect_step_data 0x100003aac 0x41 (by decide) 7 (.sib 12 (some 0) 2 (.d8 0xc)) (by decide) (by decide) (by decide))
    (mov_r32_m32_effect_exact_data 0x100003aac 0x41 (by decide) 7 (.sib 12 (some 0) 2 (.d8 0xc)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem step3ab1 (h : CertCursor itemCode origin s 0x3ab1) :
    ∃ t, CertCursor itemCode origin t 0x3ab8 ∧
      gpr t = setReg (gpr s) 0 (0x1009e7770) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3ab8
    (lea_r64_effect_step 0x100003ab1 0x48 (by decide) 0 (.rip 0x9e3cb8) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100003ab1 0x48 (by decide) 0 (.rip 0x9e3cb8) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem step3ab8 (h : CertCursor itemCode origin s 0x3ab8) :
    ∃ t, CertCursor itemCode origin t 0x3abb ∧
      gpr t = setReg (gpr s) 7 (gpr s 7 + gpr s 0) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3abb
    (add_r64_r64_effect_step 0x100003ab8 0x48 0xc7 (by decide) (by decide))
    (add_r64_r64_effect_exact 0x100003ab8 0x48 0xc7 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.flags,.rip]; simp; exact ne) rfl

theorem step3abb (h : CertCursor itemCode origin s 0x3abb) :
    ∃ t, CertCursor itemCode origin t 0x3ac2 ∧
      gpr t = setReg (gpr s) 6 (0x100027392) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3ac2
    (lea_r64_effect_step 0x100003abb 0x48 (by decide) 6 (.rip 0x238d0) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100003abb 0x48 (by decide) 6 (.rip 0x238d0) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem step3ac2 [DataModel σ] [StackModel σ] (h : Binary.Site itemCode s 0x3ac2)
    (w : DataWritable s (pushAddr s) 8) : ∃ t, Pushed s t 0xe0 (pcAt 0x3ac7) ∧ CertStep s t :=
  Checked.direct h w 0xe0 0x3ac7 0xffffc619 rfl rfl rfl rfl (by decide)

theorem step3ac7 (h : CertCursor itemCode origin s 0x3ac7) :
    ∃ t, CertCursor itemCode origin t 0x3ace ∧
      gpr t = setReg (gpr s) 13 ((dword s 13 &&& 0xffffc5de).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3ace
    (and_r32_imm32_rex_effect_step 0x100003ac7 0x41 0xe5 0xffffc5de (by decide) (by decide) (by decide))
    (and_r32_imm32_rex_effect_exact 0x100003ac7 0x41 0xe5 0xffffc5de (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 13) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 13,.flags,.rip]; simp; exact ne) rfl

theorem step3ace (h : CertCursor itemCode origin s 0x3ace) :
    ∃ t, CertCursor itemCode origin t 0x3ad1 ∧
      gpr t = setReg (gpr s) 13 ((dword s 13 ||| dword s 0).setWidth 64) ∧
      cond t 5 = !((dword s 13 ||| dword s 0) == 0) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3ad1
    (or_r32_r32_rex_effect_step 0x100003ace 0x41 0xc5 (by decide) (by decide))
    (or_r32_r32_rex_effect_exact 0x100003ace 0x41 0xc5 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · refine written (t := t) (s := s) (d := 13) e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 13,.flags,.rip]; simp; exact ne) rfl
  · have f : (CoreTransfer.status t).ZF =
        ((dword s 13 ||| dword s 0) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_5,f]

theorem step3ad1 [DataModel σ] (h : CertCursor itemCode origin s 0x3ad1) :
    ∃ t, CertCursor itemCode origin t (if cond s 5 then 0x3fa9 else 0x3ad7) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 5 then 0x3fa9 else 0x3ad7)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100003ad1)
      (jcc_rel32_effect_step 0x100003ad1 5 0x4d2) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100003ad1)
      (jcc_rel32_effect_exact 0x100003ad1 5 0x4d2) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0x3fa9 else pcAt 0x3ad7) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem step3ad7 [DataModel σ] (h : CertCursor itemCode origin s 0x3ad7) (rd : DataReadable s (gpr s 5 + (-176#64)) 4) :
    ∃ t, CertCursor itemCode origin t 0x3add ∧
      gpr t = setReg (gpr s) 7 ((memLoad s.external (gpr s 5 + (-176#64)) 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3add
    (mov_r32_m32_low_effect_step_data 0x100003ad7 7 (.base 5 (.d32 0xffffff50)) (by decide) (by decide) (by decide))
    (mov_r32_m32_low_effect_exact_data 0x100003ad7 7 (.base 5 (.d32 0xffffff50)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem step3add (h : CertCursor itemCode origin s 0x3add) :
    ∃ t, CertCursor itemCode origin t 0x3ae4 ∧
      gpr t = setReg (gpr s) 6 (0x100027786) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3ae4
    (lea_r64_effect_step 0x100003add 0x48 (by decide) 6 (.rip 0x23ca2) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100003add 0x48 (by decide) 6 (.rip 0x23ca2) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem step3ae4 (h : CertCursor itemCode origin s 0x3ae4) :
    ∃ t, CertCursor itemCode origin t 0x3ae6 ∧
      gpr t = setReg (gpr s) 2 ((dword s 2 ^^^ dword s 2).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3ae6
    (xor_r32_r32_effect_step 0x100003ae4 0xd2 (by decide))
    (xor_r32_r32_effect_exact 0x100003ae4 0xd2 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.flags,.rip]; simp; exact ne) rfl

theorem step3ae6 [DataModel σ] [StackModel σ] (h : Binary.Site itemCode s 0x3ae6)
    (w : DataWritable s (pushAddr s) 8) : ∃ t, Pushed s t 0x472c (pcAt 0x3aeb) ∧ CertStep s t :=
  Checked.direct h w 0x472c 0x3aeb 0xc41 rfl rfl rfl rfl (by decide)

theorem step3aeb (h : CertCursor itemCode origin s 0x3aeb) :
    ∃ t, CertCursor itemCode origin t 0x3aed ∧
      gpr t = gpr s ∧
      cond t 4 = (dword s 0 == 0) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3aed
    (test_r32_r32_effect_step 0x100003aeb 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x100003aeb 0xc0 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((dword s 0 &&& dword s 0) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,f,BitVec.and_self]

theorem step3aed [DataModel σ] (h : CertCursor itemCode origin s 0x3aed) :
    ∃ t, CertCursor itemCode origin t (if cond s 4 then 0x3fa9 else 0x3af3) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 4 then 0x3fa9 else 0x3af3)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100003aed)
      (jcc_rel32_effect_step 0x100003aed 4 0x4b6) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100003aed)
      (jcc_rel32_effect_exact 0x100003aed 4 0x4b6) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x3fa9 else pcAt 0x3af3) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem step3af3 [DataModel σ] (h : CertCursor itemCode origin s 0x3af3) (rd : DataReadable s (gpr s 5 + (-180#64)) 4) :
    ∃ t, CertCursor itemCode origin t 0x3af9 ∧
      gpr t = setReg (gpr s) 7 ((memLoad s.external (gpr s 5 + (-180#64)) 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3af9
    (mov_r32_m32_low_effect_step_data 0x100003af3 7 (.base 5 (.d32 0xffffff4c)) (by decide) (by decide) (by decide))
    (mov_r32_m32_low_effect_exact_data 0x100003af3 7 (.base 5 (.d32 0xffffff4c)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem step3af9 (h : CertCursor itemCode origin s 0x3af9) :
    ∃ t, CertCursor itemCode origin t 0x3b00 ∧
      gpr t = setReg (gpr s) 6 (0x10002788f) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3b00
    (lea_r64_effect_step 0x100003af9 0x48 (by decide) 6 (.rip 0x23d8f) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100003af9 0x48 (by decide) 6 (.rip 0x23d8f) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem step3b00 (h : CertCursor itemCode origin s 0x3b00) :
    ∃ t, CertCursor itemCode origin t 0x3b02 ∧
      gpr t = setReg (gpr s) 2 ((dword s 2 ^^^ dword s 2).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3b02
    (xor_r32_r32_effect_step 0x100003b00 0xd2 (by decide))
    (xor_r32_r32_effect_exact 0x100003b00 0xd2 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.flags,.rip]; simp; exact ne) rfl

theorem step3b02 [DataModel σ] [StackModel σ] (h : Binary.Site itemCode s 0x3b02)
    (w : DataWritable s (pushAddr s) 8) : ∃ t, Pushed s t 0x472c (pcAt 0x3b07) ∧ CertStep s t :=
  Checked.direct h w 0x472c 0x3b07 0xc25 rfl rfl rfl rfl (by decide)

theorem step3b07 (h : CertCursor itemCode origin s 0x3b07) :
    ∃ t, CertCursor itemCode origin t 0x3b09 ∧
      gpr t = gpr s ∧
      cond t 4 = (dword s 0 == 0) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3b09
    (test_r32_r32_effect_step 0x100003b07 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x100003b07 0xc0 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((dword s 0 &&& dword s 0) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,f,BitVec.and_self]

theorem step3b09 [DataModel σ] (h : CertCursor itemCode origin s 0x3b09) :
    ∃ t, CertCursor itemCode origin t (if cond s 4 then 0x3fa9 else 0x3b0f) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 4 then 0x3fa9 else 0x3b0f)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100003b09)
      (jcc_rel32_effect_step 0x100003b09 4 0x49a) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100003b09)
      (jcc_rel32_effect_exact 0x100003b09 4 0x49a) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x3fa9 else pcAt 0x3b0f) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem step3b0f [DataModel σ] (h : CertCursor itemCode origin s 0x3b0f) (rd : DataReadable s (gpr s 5 + (-172#64)) 4) :
    ∃ t, CertCursor itemCode origin t 0x3b15 ∧
      gpr t = setReg (gpr s) 7 ((memLoad s.external (gpr s 5 + (-172#64)) 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3b15
    (mov_r32_m32_low_effect_step_data 0x100003b0f 7 (.base 5 (.d32 0xffffff54)) (by decide) (by decide) (by decide))
    (mov_r32_m32_low_effect_exact_data 0x100003b0f 7 (.base 5 (.d32 0xffffff54)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem step3b15 (h : CertCursor itemCode origin s 0x3b15) :
    ∃ t, CertCursor itemCode origin t 0x3b1a ∧
      gpr t = setReg (gpr s) 6 (((0x100000 : BitVec 32)).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3b1a
    (mov_r32_imm32_effect_step 0x100003b15 0xbe (by decide) 0x100000)
    (mov_r32_imm32_effect_exact 0x100003b15 0xbe (by decide) 0x100000)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem step3b1a (h : CertCursor itemCode origin s 0x3b1a) :
    ∃ t, CertCursor itemCode origin t 0x3b1c ∧
      gpr t = setReg (gpr s) 2 ((dword s 2 ^^^ dword s 2).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3b1c
    (xor_r32_r32_effect_step 0x100003b1a 0xd2 (by decide))
    (xor_r32_r32_effect_exact 0x100003b1a 0xd2 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.flags,.rip]; simp; exact ne) rfl

theorem step3b1c [DataModel σ] [StackModel σ] (h : Binary.Site itemCode s 0x3b1c)
    (w : DataWritable s (pushAddr s) 8) : ∃ t, Pushed s t 0x46de (pcAt 0x3b21) ∧ CertStep s t :=
  Checked.direct h w 0x46de 0x3b21 0xbbd rfl rfl rfl rfl (by decide)

theorem step3b21 [DataModel σ] [StackModel σ] (h : CertCursor itemCode origin s 0x3b21) :
    ∃ t, CertCursor itemCode origin t 0x3e36 ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h 0x3e36
    (jmp_rel32_effect_step_data 0x100003b21 0x310 (Nat.lt_of_lt_of_le (by decide) h.wide))
    (jmp_rel32_effect_exact_data 0x100003b21 0x310 (Nat.lt_of_lt_of_le (by decide) h.wide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked.ProjectItem
