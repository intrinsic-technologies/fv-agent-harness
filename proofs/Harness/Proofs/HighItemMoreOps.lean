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

theorem step3c3a (h : CertCursor moreCode origin s 0x3c3a) :
    ∃ t, CertCursor moreCode origin t 0x3c42 ∧
      gpr t = setReg (gpr s) 14 (((gpr s 13 <<< (2 : Nat)) + 0x0)) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3c42
    (lea_r64_effect_step 0x100003c3a 0x4e (by decide) 6 (.abs (some 13) 2 0x0) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100003c3a 0x4e (by decide) 6 (.abs (some 13) 2 0x0) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 14) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 14,.rip]; simp; exact ne) rfl

theorem step3c42 (h : CertCursor moreCode origin s 0x3c42) :
    ∃ t, CertCursor moreCode origin t 0x3c45 ∧
      gpr t = setReg (gpr s) 14 (gpr s 14 + gpr s 13) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3c45
    (add_r64_r64_effect_step 0x100003c42 0x4d 0xee (by decide) (by decide))
    (add_r64_r64_effect_exact 0x100003c42 0x4d 0xee (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 14) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 14,.flags,.rip]; simp; exact ne) rfl

theorem step3c45 [DataModel σ] (h : CertCursor moreCode origin s 0x3c45) (rd : DataReadable s (gpr s 12 + (gpr s 14 <<< (2 : Nat)) + 0) 4) :
    ∃ t, CertCursor moreCode origin t 0x3c4a ∧
      gpr t = gpr s ∧
      cond t 5 = !(memLoad s.external (gpr s 12 + (gpr s 14 <<< (2 : Nat)) + 0) 32 == (0x3 : BitVec 32)) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3c4a
    (cmp_m32_imm8_rex_effect_step_data 0x100003c45 0x43 (by decide) (.sib 12 (some 14) 2 .none) (by decide) (by decide) (by decide) 0x3)
    (cmp_m32_imm8_rex_effect_exact_data 0x100003c45 0x43 (by decide) (.sib 12 (some 14) 2 .none) (by decide) (by decide) (by decide) 0x3)
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (memLoad s.external (gpr s 12 + (gpr s 14 <<< (2 : Nat)) + 0) 32) ((0x3 : BitVec 32)) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

theorem step3c4a [DataModel σ] (h : CertCursor moreCode origin s 0x3c4a) :
    ∃ t, CertCursor moreCode origin t (if cond s 5 then 0x3fa9 else 0x3c50) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 5 then 0x3fa9 else 0x3c50)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100003c4a)
      (jcc_rel32_effect_step 0x100003c4a 5 0x359) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100003c4a)
      (jcc_rel32_effect_exact 0x100003c4a 5 0x359) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0x3fa9 else pcAt 0x3c50) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem step3c50 [DataModel σ] (h : CertCursor moreCode origin s 0x3c50) (rd : DataReadable s (gpr s 12 + (gpr s 14 <<< (2 : Nat)) + 0xc) 4) :
    ∃ t, CertCursor moreCode origin t 0x3c55 ∧
      gpr t = setReg (gpr s) 7 ((memLoad s.external (gpr s 12 + (gpr s 14 <<< (2 : Nat)) + 0xc) 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3c55
    (mov_r32_m32_effect_step_data 0x100003c50 0x43 (by decide) 7 (.sib 12 (some 14) 2 (.d8 0xc)) (by decide) (by decide) (by decide))
    (mov_r32_m32_effect_exact_data 0x100003c50 0x43 (by decide) 7 (.sib 12 (some 14) 2 (.d8 0xc)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem step3c55 (h : CertCursor moreCode origin s 0x3c55) :
    ∃ t, CertCursor moreCode origin t 0x3c5c ∧
      gpr t = setReg (gpr s) 0 (0x1009e7770) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3c5c
    (lea_r64_effect_step 0x100003c55 0x48 (by decide) 0 (.rip 0x9e3b14) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100003c55 0x48 (by decide) 0 (.rip 0x9e3b14) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem step3c5c (h : CertCursor moreCode origin s 0x3c5c) :
    ∃ t, CertCursor moreCode origin t 0x3c5f ∧
      gpr t = setReg (gpr s) 7 (gpr s 7 + gpr s 0) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3c5f
    (add_r64_r64_effect_step 0x100003c5c 0x48 0xc7 (by decide) (by decide))
    (add_r64_r64_effect_exact 0x100003c5c 0x48 0xc7 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.flags,.rip]; simp; exact ne) rfl

theorem step3c5f (h : CertCursor moreCode origin s 0x3c5f) :
    ∃ t, CertCursor moreCode origin t 0x3c66 ∧
      gpr t = setReg (gpr s) 6 (0x1000274c2) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3c66
    (lea_r64_effect_step 0x100003c5f 0x48 (by decide) 6 (.rip 0x2385c) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100003c5f 0x48 (by decide) 6 (.rip 0x2385c) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem step3c66 [DataModel σ] [StackModel σ] (h : Binary.Site moreCode s 0x3c66)
    (w : DataWritable s (pushAddr s) 8) : ∃ t, Pushed s t 0xe0 (pcAt 0x3c6b) ∧ CertStep s t :=
  Checked.direct h w 0xe0 0x3c6b 0xffffc475 rfl rfl rfl rfl (by decide)

theorem step3c6b (h : CertCursor moreCode origin s 0x3c6b) :
    ∃ t, CertCursor moreCode origin t 0x3c6d ∧
      gpr t = gpr s ∧
      cond t 4 = (dword s 0 == 0) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3c6d
    (test_r32_r32_effect_step 0x100003c6b 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x100003c6b 0xc0 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((dword s 0 &&& dword s 0) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,f,BitVec.and_self]

theorem step3c6d [DataModel σ] (h : CertCursor moreCode origin s 0x3c6d) :
    ∃ t, CertCursor moreCode origin t (if cond s 4 then 0x3dfa else 0x3c73) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 4 then 0x3dfa else 0x3c73)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100003c6d)
      (jcc_rel32_effect_step 0x100003c6d 4 0x187) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100003c6d)
      (jcc_rel32_effect_exact 0x100003c6d 4 0x187) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x3dfa else pcAt 0x3c73) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem step3c73 (h : CertCursor moreCode origin s 0x3c73) :
    ∃ t, CertCursor moreCode origin t 0x3c77 ∧
      gpr t = setReg (gpr s) 13 ((gpr s 12 + (gpr s 14 <<< (2 : Nat)) + 0)) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3c77
    (lea_r64_effect_step 0x100003c73 0x4f (by decide) 5 (.sib 12 (some 14) 2 .none) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100003c73 0x4f (by decide) 5 (.sib 12 (some 14) 2 .none) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 13) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 13,.rip]; simp; exact ne) rfl

theorem step3c77 [DataModel σ] (h : CertCursor moreCode origin s 0x3c77) (rd : DataReadable s (gpr s 13 + 0x0) 4) :
    ∃ t, CertCursor moreCode origin t 0x3c7c ∧
      gpr t = gpr s ∧
      cond t 5 = !(memLoad s.external (gpr s 13 + 0x0) 32 == (0x3 : BitVec 32)) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3c7c
    (cmp_m32_imm8_rex_effect_step_data 0x100003c77 0x41 (by decide) (.base 13 (.d8 0x0)) (by decide) (by decide) (by decide) 0x3)
    (cmp_m32_imm8_rex_effect_exact_data 0x100003c77 0x41 (by decide) (.base 13 (.d8 0x0)) (by decide) (by decide) (by decide) 0x3)
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (memLoad s.external (gpr s 13 + 0x0) 32) ((0x3 : BitVec 32)) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

theorem step3c7c [DataModel σ] (h : CertCursor moreCode origin s 0x3c7c) :
    ∃ t, CertCursor moreCode origin t (if cond s 5 then 0x3fa9 else 0x3c82) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 5 then 0x3fa9 else 0x3c82)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100003c7c)
      (jcc_rel32_effect_step 0x100003c7c 5 0x327) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100003c7c)
      (jcc_rel32_effect_exact 0x100003c7c 5 0x327) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0x3fa9 else pcAt 0x3c82) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem step3c82 (h : CertCursor moreCode origin s 0x3c82) :
    ∃ t, CertCursor moreCode origin t 0x3c86 ∧
      gpr t = setReg (gpr s) 14 ((gpr s 12 + (gpr s 14 <<< (2 : Nat)) + 0)) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3c86
    (lea_r64_effect_step 0x100003c82 0x4f (by decide) 6 (.sib 12 (some 14) 2 .none) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100003c82 0x4f (by decide) 6 (.sib 12 (some 14) 2 .none) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 14) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 14,.rip]; simp; exact ne) rfl

theorem step3c86 (h : CertCursor moreCode origin s 0x3c86) :
    ∃ t, CertCursor moreCode origin t 0x3c8a ∧
      gpr t = setReg (gpr s) 14 (gpr s 14 + 0xc) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3c8a
    (add_r64_imm8_effect_step 0x100003c86 0x49 0xc6 0xc (by decide) (by decide) (by decide))
    (add_r64_imm8_effect_exact 0x100003c86 0x49 0xc6 0xc (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 14) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 14,.flags,.rip]; simp; exact ne) rfl

theorem step3c8a [DataModel σ] (h : CertCursor moreCode origin s 0x3c8a) (rd : DataReadable s (gpr s 14 + 0) 4) :
    ∃ t, CertCursor moreCode origin t 0x3c8d ∧
      gpr t = setReg (gpr s) 7 ((memLoad s.external (gpr s 14 + 0) 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3c8d
    (mov_r32_m32_effect_step_data 0x100003c8a 0x41 (by decide) 7 (.base 14 .none) (by decide) (by decide) (by decide))
    (mov_r32_m32_effect_exact_data 0x100003c8a 0x41 (by decide) 7 (.base 14 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem step3c8d (h : CertCursor moreCode origin s 0x3c8d) :
    ∃ t, CertCursor moreCode origin t 0x3c94 ∧
      gpr t = setReg (gpr s) 0 (0x1009e7770) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3c94
    (lea_r64_effect_step 0x100003c8d 0x48 (by decide) 0 (.rip 0x9e3adc) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100003c8d 0x48 (by decide) 0 (.rip 0x9e3adc) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem step3c94 (h : CertCursor moreCode origin s 0x3c94) :
    ∃ t, CertCursor moreCode origin t 0x3c97 ∧
      gpr t = setReg (gpr s) 7 (gpr s 7 + gpr s 0) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3c97
    (add_r64_r64_effect_step 0x100003c94 0x48 0xc7 (by decide) (by decide))
    (add_r64_r64_effect_exact 0x100003c94 0x48 0xc7 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.flags,.rip]; simp; exact ne) rfl

theorem step3c97 (h : CertCursor moreCode origin s 0x3c97) :
    ∃ t, CertCursor moreCode origin t 0x3c9e ∧
      gpr t = setReg (gpr s) 6 (0x1000274fe) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3c9e
    (lea_r64_effect_step 0x100003c97 0x48 (by decide) 6 (.rip 0x23860) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100003c97 0x48 (by decide) 6 (.rip 0x23860) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem step3c9e [DataModel σ] [StackModel σ] (h : Binary.Site moreCode s 0x3c9e)
    (w : DataWritable s (pushAddr s) 8) : ∃ t, Pushed s t 0xe0 (pcAt 0x3ca3) ∧ CertStep s t :=
  Checked.direct h w 0xe0 0x3ca3 0xffffc43d rfl rfl rfl rfl (by decide)

theorem step3ca3 (h : CertCursor moreCode origin s 0x3ca3) :
    ∃ t, CertCursor moreCode origin t 0x3ca5 ∧
      gpr t = gpr s ∧
      cond t 4 = (dword s 0 == 0) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3ca5
    (test_r32_r32_effect_step 0x100003ca3 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x100003ca3 0xc0 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((dword s 0 &&& dword s 0) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,f,BitVec.and_self]

theorem step3ca5 [DataModel σ] (h : CertCursor moreCode origin s 0x3ca5) :
    ∃ t, CertCursor moreCode origin t (if cond s 4 then 0x3dfe else 0x3cab) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 4 then 0x3dfe else 0x3cab)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100003ca5)
      (jcc_rel32_effect_step 0x100003ca5 4 0x153) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100003ca5)
      (jcc_rel32_effect_exact 0x100003ca5 4 0x153) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x3dfe else pcAt 0x3cab) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem step3cab [DataModel σ] (h : CertCursor moreCode origin s 0x3cab) (rd : DataReadable s (gpr s 13 + 0x0) 4) :
    ∃ t, CertCursor moreCode origin t 0x3cb0 ∧
      gpr t = gpr s ∧
      cond t 5 = !(memLoad s.external (gpr s 13 + 0x0) 32 == (0x3 : BitVec 32)) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3cb0
    (cmp_m32_imm8_rex_effect_step_data 0x100003cab 0x41 (by decide) (.base 13 (.d8 0x0)) (by decide) (by decide) (by decide) 0x3)
    (cmp_m32_imm8_rex_effect_exact_data 0x100003cab 0x41 (by decide) (.base 13 (.d8 0x0)) (by decide) (by decide) (by decide) 0x3)
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (memLoad s.external (gpr s 13 + 0x0) 32) ((0x3 : BitVec 32)) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

theorem step3cb0 [DataModel σ] (h : CertCursor moreCode origin s 0x3cb0) :
    ∃ t, CertCursor moreCode origin t (if cond s 5 then 0x3fa9 else 0x3cb6) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 5 then 0x3fa9 else 0x3cb6)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100003cb0)
      (jcc_rel32_effect_step 0x100003cb0 5 0x2f3) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100003cb0)
      (jcc_rel32_effect_exact 0x100003cb0 5 0x2f3) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0x3fa9 else pcAt 0x3cb6) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem step3cb6 [DataModel σ] (h : CertCursor moreCode origin s 0x3cb6) (rd : DataReadable s (gpr s 14 + 0) 4) :
    ∃ t, CertCursor moreCode origin t 0x3cb9 ∧
      gpr t = setReg (gpr s) 7 ((memLoad s.external (gpr s 14 + 0) 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3cb9
    (mov_r32_m32_effect_step_data 0x100003cb6 0x41 (by decide) 7 (.base 14 .none) (by decide) (by decide) (by decide))
    (mov_r32_m32_effect_exact_data 0x100003cb6 0x41 (by decide) 7 (.base 14 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem step3cb9 (h : CertCursor moreCode origin s 0x3cb9) :
    ∃ t, CertCursor moreCode origin t 0x3cc0 ∧
      gpr t = setReg (gpr s) 0 (0x1009e7770) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3cc0
    (lea_r64_effect_step 0x100003cb9 0x48 (by decide) 0 (.rip 0x9e3ab0) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100003cb9 0x48 (by decide) 0 (.rip 0x9e3ab0) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem step3cc0 (h : CertCursor moreCode origin s 0x3cc0) :
    ∃ t, CertCursor moreCode origin t 0x3cc3 ∧
      gpr t = setReg (gpr s) 7 (gpr s 7 + gpr s 0) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3cc3
    (add_r64_r64_effect_step 0x100003cc0 0x48 0xc7 (by decide) (by decide))
    (add_r64_r64_effect_exact 0x100003cc0 0x48 0xc7 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.flags,.rip]; simp; exact ne) rfl

theorem step3cc3 (h : CertCursor moreCode origin s 0x3cc3) :
    ∃ t, CertCursor moreCode origin t 0x3cca ∧
      gpr t = setReg (gpr s) 6 (0x1000275e8) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3cca
    (lea_r64_effect_step 0x100003cc3 0x48 (by decide) 6 (.rip 0x2391e) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100003cc3 0x48 (by decide) 6 (.rip 0x2391e) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem step3cca [DataModel σ] [StackModel σ] (h : Binary.Site moreCode s 0x3cca)
    (w : DataWritable s (pushAddr s) 8) : ∃ t, Pushed s t 0xe0 (pcAt 0x3ccf) ∧ CertStep s t :=
  Checked.direct h w 0xe0 0x3ccf 0xffffc411 rfl rfl rfl rfl (by decide)

theorem step3ccf (h : CertCursor moreCode origin s 0x3ccf) :
    ∃ t, CertCursor moreCode origin t 0x3cd1 ∧
      gpr t = gpr s ∧
      cond t 4 = (dword s 0 == 0) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3cd1
    (test_r32_r32_effect_step 0x100003ccf 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x100003ccf 0xc0 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((dword s 0 &&& dword s 0) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,f,BitVec.and_self]

theorem step3cd1 [DataModel σ] (h : CertCursor moreCode origin s 0x3cd1) :
    ∃ t, CertCursor moreCode origin t (if cond s 4 then 0x3e05 else 0x3cd7) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 4 then 0x3e05 else 0x3cd7)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100003cd1)
      (jcc_rel32_effect_step 0x100003cd1 4 0x12e) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100003cd1)
      (jcc_rel32_effect_exact 0x100003cd1 4 0x12e) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x3e05 else pcAt 0x3cd7) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem step3cd7 [DataModel σ] (h : CertCursor moreCode origin s 0x3cd7) (rd : DataReadable s (gpr s 13 + 0x0) 4) :
    ∃ t, CertCursor moreCode origin t 0x3cdc ∧
      gpr t = gpr s ∧
      cond t 5 = !(memLoad s.external (gpr s 13 + 0x0) 32 == (0x3 : BitVec 32)) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3cdc
    (cmp_m32_imm8_rex_effect_step_data 0x100003cd7 0x41 (by decide) (.base 13 (.d8 0x0)) (by decide) (by decide) (by decide) 0x3)
    (cmp_m32_imm8_rex_effect_exact_data 0x100003cd7 0x41 (by decide) (.base 13 (.d8 0x0)) (by decide) (by decide) (by decide) 0x3)
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (memLoad s.external (gpr s 13 + 0x0) 32) ((0x3 : BitVec 32)) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

theorem step3cdc [DataModel σ] (h : CertCursor moreCode origin s 0x3cdc) :
    ∃ t, CertCursor moreCode origin t (if cond s 5 then 0x3fa9 else 0x3ce2) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 5 then 0x3fa9 else 0x3ce2)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100003cdc)
      (jcc_rel32_effect_step 0x100003cdc 5 0x2c7) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100003cdc)
      (jcc_rel32_effect_exact 0x100003cdc 5 0x2c7) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0x3fa9 else pcAt 0x3ce2) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem step3ce2 [DataModel σ] (h : CertCursor moreCode origin s 0x3ce2) (rd : DataReadable s (gpr s 14 + 0) 4) :
    ∃ t, CertCursor moreCode origin t 0x3ce5 ∧
      gpr t = setReg (gpr s) 7 ((memLoad s.external (gpr s 14 + 0) 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3ce5
    (mov_r32_m32_effect_step_data 0x100003ce2 0x41 (by decide) 7 (.base 14 .none) (by decide) (by decide) (by decide))
    (mov_r32_m32_effect_exact_data 0x100003ce2 0x41 (by decide) 7 (.base 14 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem step3ce5 (h : CertCursor moreCode origin s 0x3ce5) :
    ∃ t, CertCursor moreCode origin t 0x3cec ∧
      gpr t = setReg (gpr s) 0 (0x1009e7770) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3cec
    (lea_r64_effect_step 0x100003ce5 0x48 (by decide) 0 (.rip 0x9e3a84) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100003ce5 0x48 (by decide) 0 (.rip 0x9e3a84) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem step3cec (h : CertCursor moreCode origin s 0x3cec) :
    ∃ t, CertCursor moreCode origin t 0x3cef ∧
      gpr t = setReg (gpr s) 7 (gpr s 7 + gpr s 0) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3cef
    (add_r64_r64_effect_step 0x100003cec 0x48 0xc7 (by decide) (by decide))
    (add_r64_r64_effect_exact 0x100003cec 0x48 0xc7 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.flags,.rip]; simp; exact ne) rfl

theorem step3cef (h : CertCursor moreCode origin s 0x3cef) :
    ∃ t, CertCursor moreCode origin t 0x3cf6 ∧
      gpr t = setReg (gpr s) 6 (0x100027718) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3cf6
    (lea_r64_effect_step 0x100003cef 0x48 (by decide) 6 (.rip 0x23a22) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100003cef 0x48 (by decide) 6 (.rip 0x23a22) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem step3cf6 [DataModel σ] [StackModel σ] (h : Binary.Site moreCode s 0x3cf6)
    (w : DataWritable s (pushAddr s) 8) : ∃ t, Pushed s t 0xe0 (pcAt 0x3cfb) ∧ CertStep s t :=
  Checked.direct h w 0xe0 0x3cfb 0xffffc3e5 rfl rfl rfl rfl (by decide)

theorem step3cfb (h : CertCursor moreCode origin s 0x3cfb) :
    ∃ t, CertCursor moreCode origin t 0x3cfd ∧
      gpr t = gpr s ∧
      cond t 4 = (dword s 0 == 0) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3cfd
    (test_r32_r32_effect_step 0x100003cfb 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x100003cfb 0xc0 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((dword s 0 &&& dword s 0) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,f,BitVec.and_self]

theorem step3cfd [DataModel σ] (h : CertCursor moreCode origin s 0x3cfd) :
    ∃ t, CertCursor moreCode origin t (if cond s 4 then 0x3e0c else 0x3d03) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 4 then 0x3e0c else 0x3d03)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100003cfd)
      (jcc_rel32_effect_step 0x100003cfd 4 0x109) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100003cfd)
      (jcc_rel32_effect_exact 0x100003cfd 4 0x109) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x3e0c else pcAt 0x3d03) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem step3d03 [DataModel σ] (h : CertCursor moreCode origin s 0x3d03) (rd : DataReadable s (gpr s 13 + 0x0) 4) :
    ∃ t, CertCursor moreCode origin t 0x3d08 ∧
      gpr t = gpr s ∧
      cond t 5 = !(memLoad s.external (gpr s 13 + 0x0) 32 == (0x3 : BitVec 32)) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3d08
    (cmp_m32_imm8_rex_effect_step_data 0x100003d03 0x41 (by decide) (.base 13 (.d8 0x0)) (by decide) (by decide) (by decide) 0x3)
    (cmp_m32_imm8_rex_effect_exact_data 0x100003d03 0x41 (by decide) (.base 13 (.d8 0x0)) (by decide) (by decide) (by decide) 0x3)
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (memLoad s.external (gpr s 13 + 0x0) 32) ((0x3 : BitVec 32)) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

theorem step3d08 [DataModel σ] (h : CertCursor moreCode origin s 0x3d08) :
    ∃ t, CertCursor moreCode origin t (if cond s 5 then 0x3fa9 else 0x3d0e) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 5 then 0x3fa9 else 0x3d0e)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100003d08)
      (jcc_rel32_effect_step 0x100003d08 5 0x29b) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100003d08)
      (jcc_rel32_effect_exact 0x100003d08 5 0x29b) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0x3fa9 else pcAt 0x3d0e) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem step3d0e [DataModel σ] (h : CertCursor moreCode origin s 0x3d0e) (rd : DataReadable s (gpr s 14 + 0) 4) :
    ∃ t, CertCursor moreCode origin t 0x3d11 ∧
      gpr t = setReg (gpr s) 7 ((memLoad s.external (gpr s 14 + 0) 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3d11
    (mov_r32_m32_effect_step_data 0x100003d0e 0x41 (by decide) 7 (.base 14 .none) (by decide) (by decide) (by decide))
    (mov_r32_m32_effect_exact_data 0x100003d0e 0x41 (by decide) 7 (.base 14 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem step3d11 (h : CertCursor moreCode origin s 0x3d11) :
    ∃ t, CertCursor moreCode origin t 0x3d18 ∧
      gpr t = setReg (gpr s) 0 (0x1009e7770) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3d18
    (lea_r64_effect_step 0x100003d11 0x48 (by decide) 0 (.rip 0x9e3a58) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100003d11 0x48 (by decide) 0 (.rip 0x9e3a58) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem step3d18 (h : CertCursor moreCode origin s 0x3d18) :
    ∃ t, CertCursor moreCode origin t 0x3d1b ∧
      gpr t = setReg (gpr s) 7 (gpr s 7 + gpr s 0) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3d1b
    (add_r64_r64_effect_step 0x100003d18 0x48 0xc7 (by decide) (by decide))
    (add_r64_r64_effect_exact 0x100003d18 0x48 0xc7 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.flags,.rip]; simp; exact ne) rfl

theorem step3d1b (h : CertCursor moreCode origin s 0x3d1b) :
    ∃ t, CertCursor moreCode origin t 0x3d22 ∧
      gpr t = setReg (gpr s) 6 (0x100027000) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3d22
    (lea_r64_effect_step 0x100003d1b 0x48 (by decide) 6 (.rip 0x232de) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100003d1b 0x48 (by decide) 6 (.rip 0x232de) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem step3d22 [DataModel σ] [StackModel σ] (h : Binary.Site moreCode s 0x3d22)
    (w : DataWritable s (pushAddr s) 8) : ∃ t, Pushed s t 0xe0 (pcAt 0x3d27) ∧ CertStep s t :=
  Checked.direct h w 0xe0 0x3d27 0xffffc3b9 rfl rfl rfl rfl (by decide)

theorem step3d27 (h : CertCursor moreCode origin s 0x3d27) :
    ∃ t, CertCursor moreCode origin t 0x3d29 ∧
      gpr t = gpr s ∧
      cond t 4 = (dword s 0 == 0) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3d29
    (test_r32_r32_effect_step 0x100003d27 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x100003d27 0xc0 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((dword s 0 &&& dword s 0) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,f,BitVec.and_self]

theorem step3d29 [DataModel σ] (h : CertCursor moreCode origin s 0x3d29) :
    ∃ t, CertCursor moreCode origin t (if cond s 4 then 0x3e13 else 0x3d2f) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 4 then 0x3e13 else 0x3d2f)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100003d29)
      (jcc_rel32_effect_step 0x100003d29 4 0xe4) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100003d29)
      (jcc_rel32_effect_exact 0x100003d29 4 0xe4) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x3e13 else pcAt 0x3d2f) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem step3d2f [DataModel σ] (h : CertCursor moreCode origin s 0x3d2f) (rd : DataReadable s (gpr s 13 + 0x0) 4) :
    ∃ t, CertCursor moreCode origin t 0x3d34 ∧
      gpr t = gpr s ∧
      cond t 5 = !(memLoad s.external (gpr s 13 + 0x0) 32 == (0x3 : BitVec 32)) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3d34
    (cmp_m32_imm8_rex_effect_step_data 0x100003d2f 0x41 (by decide) (.base 13 (.d8 0x0)) (by decide) (by decide) (by decide) 0x3)
    (cmp_m32_imm8_rex_effect_exact_data 0x100003d2f 0x41 (by decide) (.base 13 (.d8 0x0)) (by decide) (by decide) (by decide) 0x3)
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (memLoad s.external (gpr s 13 + 0x0) 32) ((0x3 : BitVec 32)) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

theorem step3d34 [DataModel σ] (h : CertCursor moreCode origin s 0x3d34) :
    ∃ t, CertCursor moreCode origin t (if cond s 5 then 0x3fa9 else 0x3d3a) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 5 then 0x3fa9 else 0x3d3a)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100003d34)
      (jcc_rel32_effect_step 0x100003d34 5 0x26f) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100003d34)
      (jcc_rel32_effect_exact 0x100003d34 5 0x26f) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0x3fa9 else pcAt 0x3d3a) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem step3d3a [DataModel σ] (h : CertCursor moreCode origin s 0x3d3a) (rd : DataReadable s (gpr s 14 + 0) 4) :
    ∃ t, CertCursor moreCode origin t 0x3d3d ∧
      gpr t = setReg (gpr s) 7 ((memLoad s.external (gpr s 14 + 0) 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3d3d
    (mov_r32_m32_effect_step_data 0x100003d3a 0x41 (by decide) 7 (.base 14 .none) (by decide) (by decide) (by decide))
    (mov_r32_m32_effect_exact_data 0x100003d3a 0x41 (by decide) 7 (.base 14 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem step3d3d (h : CertCursor moreCode origin s 0x3d3d) :
    ∃ t, CertCursor moreCode origin t 0x3d44 ∧
      gpr t = setReg (gpr s) 0 (0x1009e7770) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3d44
    (lea_r64_effect_step 0x100003d3d 0x48 (by decide) 0 (.rip 0x9e3a2c) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100003d3d 0x48 (by decide) 0 (.rip 0x9e3a2c) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem step3d44 (h : CertCursor moreCode origin s 0x3d44) :
    ∃ t, CertCursor moreCode origin t 0x3d47 ∧
      gpr t = setReg (gpr s) 7 (gpr s 7 + gpr s 0) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3d47
    (add_r64_r64_effect_step 0x100003d44 0x48 0xc7 (by decide) (by decide))
    (add_r64_r64_effect_exact 0x100003d44 0x48 0xc7 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.flags,.rip]; simp; exact ne) rfl

theorem step3d47 (h : CertCursor moreCode origin s 0x3d47) :
    ∃ t, CertCursor moreCode origin t 0x3d4e ∧
      gpr t = setReg (gpr s) 6 (0x100027165) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3d4e
    (lea_r64_effect_step 0x100003d47 0x48 (by decide) 6 (.rip 0x23417) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100003d47 0x48 (by decide) 6 (.rip 0x23417) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem step3d4e [DataModel σ] [StackModel σ] (h : Binary.Site moreCode s 0x3d4e)
    (w : DataWritable s (pushAddr s) 8) : ∃ t, Pushed s t 0xe0 (pcAt 0x3d53) ∧ CertStep s t :=
  Checked.direct h w 0xe0 0x3d53 0xffffc38d rfl rfl rfl rfl (by decide)

theorem step3d53 (h : CertCursor moreCode origin s 0x3d53) :
    ∃ t, CertCursor moreCode origin t 0x3d55 ∧
      gpr t = gpr s ∧
      cond t 4 = (dword s 0 == 0) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3d55
    (test_r32_r32_effect_step 0x100003d53 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x100003d53 0xc0 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((dword s 0 &&& dword s 0) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,f,BitVec.and_self]

theorem step3d55 [DataModel σ] (h : CertCursor moreCode origin s 0x3d55) :
    ∃ t, CertCursor moreCode origin t (if cond s 4 then 0x3e1a else 0x3d5b) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 4 then 0x3e1a else 0x3d5b)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100003d55)
      (jcc_rel32_effect_step 0x100003d55 4 0xbf) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100003d55)
      (jcc_rel32_effect_exact 0x100003d55 4 0xbf) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x3e1a else pcAt 0x3d5b) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem step3d5b [DataModel σ] (h : CertCursor moreCode origin s 0x3d5b) (rd : DataReadable s (gpr s 13 + 0x0) 4) :
    ∃ t, CertCursor moreCode origin t 0x3d60 ∧
      gpr t = gpr s ∧
      cond t 5 = !(memLoad s.external (gpr s 13 + 0x0) 32 == (0x3 : BitVec 32)) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3d60
    (cmp_m32_imm8_rex_effect_step_data 0x100003d5b 0x41 (by decide) (.base 13 (.d8 0x0)) (by decide) (by decide) (by decide) 0x3)
    (cmp_m32_imm8_rex_effect_exact_data 0x100003d5b 0x41 (by decide) (.base 13 (.d8 0x0)) (by decide) (by decide) (by decide) 0x3)
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (memLoad s.external (gpr s 13 + 0x0) 32) ((0x3 : BitVec 32)) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

theorem step3d60 [DataModel σ] (h : CertCursor moreCode origin s 0x3d60) :
    ∃ t, CertCursor moreCode origin t (if cond s 5 then 0x3fa9 else 0x3d66) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 5 then 0x3fa9 else 0x3d66)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100003d60)
      (jcc_rel32_effect_step 0x100003d60 5 0x243) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100003d60)
      (jcc_rel32_effect_exact 0x100003d60 5 0x243) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0x3fa9 else pcAt 0x3d66) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem step3d66 [DataModel σ] (h : CertCursor moreCode origin s 0x3d66) (rd : DataReadable s (gpr s 14 + 0) 4) :
    ∃ t, CertCursor moreCode origin t 0x3d69 ∧
      gpr t = setReg (gpr s) 7 ((memLoad s.external (gpr s 14 + 0) 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3d69
    (mov_r32_m32_effect_step_data 0x100003d66 0x41 (by decide) 7 (.base 14 .none) (by decide) (by decide) (by decide))
    (mov_r32_m32_effect_exact_data 0x100003d66 0x41 (by decide) 7 (.base 14 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem step3d69 (h : CertCursor moreCode origin s 0x3d69) :
    ∃ t, CertCursor moreCode origin t 0x3d70 ∧
      gpr t = setReg (gpr s) 0 (0x1009e7770) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3d70
    (lea_r64_effect_step 0x100003d69 0x48 (by decide) 0 (.rip 0x9e3a00) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100003d69 0x48 (by decide) 0 (.rip 0x9e3a00) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem step3d70 (h : CertCursor moreCode origin s 0x3d70) :
    ∃ t, CertCursor moreCode origin t 0x3d73 ∧
      gpr t = setReg (gpr s) 7 (gpr s 7 + gpr s 0) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3d73
    (add_r64_r64_effect_step 0x100003d70 0x48 0xc7 (by decide) (by decide))
    (add_r64_r64_effect_exact 0x100003d70 0x48 0xc7 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.flags,.rip]; simp; exact ne) rfl

theorem step3d73 (h : CertCursor moreCode origin s 0x3d73) :
    ∃ t, CertCursor moreCode origin t 0x3d7a ∧
      gpr t = setReg (gpr s) 6 (0x100027492) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3d7a
    (lea_r64_effect_step 0x100003d73 0x48 (by decide) 6 (.rip 0x23718) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100003d73 0x48 (by decide) 6 (.rip 0x23718) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem step3d7a [DataModel σ] [StackModel σ] (h : Binary.Site moreCode s 0x3d7a)
    (w : DataWritable s (pushAddr s) 8) : ∃ t, Pushed s t 0xe0 (pcAt 0x3d7f) ∧ CertStep s t :=
  Checked.direct h w 0xe0 0x3d7f 0xffffc361 rfl rfl rfl rfl (by decide)

theorem step3d7f (h : CertCursor moreCode origin s 0x3d7f) :
    ∃ t, CertCursor moreCode origin t 0x3d84 ∧
      gpr t = setReg (gpr s) 6 (((0x6 : BitVec 32)).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3d84
    (mov_r32_imm32_effect_step 0x100003d7f 0xbe (by decide) 0x6)
    (mov_r32_imm32_effect_exact 0x100003d7f 0xbe (by decide) 0x6)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem step3d84 (h : CertCursor moreCode origin s 0x3d84) :
    ∃ t, CertCursor moreCode origin t 0x3d86 ∧
      gpr t = gpr s ∧
      cond t 4 = (dword s 0 == 0) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3d86
    (test_r32_r32_effect_step 0x100003d84 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x100003d84 0xc0 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((dword s 0 &&& dword s 0) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,f,BitVec.and_self]

theorem step3d86 [DataModel σ] (h : CertCursor moreCode origin s 0x3d86) :
    ∃ t, CertCursor moreCode origin t (if cond s 4 then 0x3e1f else 0x3d8c) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 4 then 0x3e1f else 0x3d8c)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100003d86)
      (jcc_rel32_effect_step 0x100003d86 4 0x93) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100003d86)
      (jcc_rel32_effect_exact 0x100003d86 4 0x93) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x3e1f else pcAt 0x3d8c) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem step3d8c [DataModel σ] [StackModel σ] (h : CertCursor moreCode origin s 0x3d8c) :
    ∃ t, CertCursor moreCode origin t 0x3fa9 ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h 0x3fa9
    (jmp_rel32_effect_step_data 0x100003d8c 0x218 (Nat.lt_of_lt_of_le (by decide) h.wide))
    (jmp_rel32_effect_exact_data 0x100003d8c 0x218 (Nat.lt_of_lt_of_le (by decide) h.wide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem step3d91 (h : CertCursor moreCode origin s 0x3d91) :
    ∃ t, CertCursor moreCode origin t 0x3d98 ∧
      gpr t = gpr s ∧
      cond t 5 = !(dword s 14 == (0xc00 : BitVec 32)) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3d98
    (cmp_r32_imm32_rex_effect_step 0x100003d91 0x41 0xfe 0xc00 (by decide) (by decide) (by decide))
    (cmp_r32_imm32_rex_effect_exact 0x100003d91 0x41 0xfe 0xc00 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 14) ((0xc00 : BitVec 32)) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

theorem step3d98 [DataModel σ] (h : CertCursor moreCode origin s 0x3d98) :
    ∃ t, CertCursor moreCode origin t (if cond s 5 then 0x3fa9 else 0x3d9e) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 5 then 0x3fa9 else 0x3d9e)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100003d98)
      (jcc_rel32_effect_step 0x100003d98 5 0x20b) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100003d98)
      (jcc_rel32_effect_exact 0x100003d98 5 0x20b) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0x3fa9 else pcAt 0x3d9e) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem step3d9e [DataModel σ] (h : CertCursor moreCode origin s 0x3d9e) (rd : DataReadable s (gpr s 5 + (-184#64)) 4) :
    ∃ t, CertCursor moreCode origin t 0x3da4 ∧
      gpr t = setReg (gpr s) 0 ((memLoad s.external (gpr s 5 + (-184#64)) 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3da4
    (mov_r32_m32_low_effect_step_data 0x100003d9e 0 (.base 5 (.d32 0xffffff48)) (by decide) (by decide) (by decide))
    (mov_r32_m32_low_effect_exact_data 0x100003d9e 0 (.base 5 (.d32 0xffffff48)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem step3da4 (h : CertCursor moreCode origin s 0x3da4) :
    ∃ t, CertCursor moreCode origin t 0x3da8 ∧
      gpr t = setReg (gpr s) 0 ((gpr s 0 + (gpr s 0 <<< (2 : Nat)) + 0)) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3da8
    (lea_r64_effect_step 0x100003da4 0x48 (by decide) 0 (.sib 0 (some 0) 2 .none) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100003da4 0x48 (by decide) 0 (.sib 0 (some 0) 2 .none) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem step3da8 [DataModel σ] (h : CertCursor moreCode origin s 0x3da8) (rd : DataReadable s (gpr s 12 + (gpr s 0 <<< (2 : Nat)) + 0) 4) :
    ∃ t, CertCursor moreCode origin t 0x3dad ∧
      gpr t = gpr s ∧
      cond t 5 = !(memLoad s.external (gpr s 12 + (gpr s 0 <<< (2 : Nat)) + 0) 32 == (0x3 : BitVec 32)) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3dad
    (cmp_m32_imm8_rex_effect_step_data 0x100003da8 0x41 (by decide) (.sib 12 (some 0) 2 .none) (by decide) (by decide) (by decide) 0x3)
    (cmp_m32_imm8_rex_effect_exact_data 0x100003da8 0x41 (by decide) (.sib 12 (some 0) 2 .none) (by decide) (by decide) (by decide) 0x3)
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (memLoad s.external (gpr s 12 + (gpr s 0 <<< (2 : Nat)) + 0) 32) ((0x3 : BitVec 32)) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

theorem step3dad [DataModel σ] (h : CertCursor moreCode origin s 0x3dad) :
    ∃ t, CertCursor moreCode origin t (if cond s 5 then 0x3fa9 else 0x3db3) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 5 then 0x3fa9 else 0x3db3)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100003dad)
      (jcc_rel32_effect_step 0x100003dad 5 0x1f6) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100003dad)
      (jcc_rel32_effect_exact 0x100003dad 5 0x1f6) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0x3fa9 else pcAt 0x3db3) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem step3db3 [DataModel σ] (h : CertCursor moreCode origin s 0x3db3) (rd : DataReadable s (gpr s 12 + (gpr s 0 <<< (2 : Nat)) + 0xc) 4) :
    ∃ t, CertCursor moreCode origin t 0x3db8 ∧
      gpr t = setReg (gpr s) 7 ((memLoad s.external (gpr s 12 + (gpr s 0 <<< (2 : Nat)) + 0xc) 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3db8
    (mov_r32_m32_effect_step_data 0x100003db3 0x41 (by decide) 7 (.sib 12 (some 0) 2 (.d8 0xc)) (by decide) (by decide) (by decide))
    (mov_r32_m32_effect_exact_data 0x100003db3 0x41 (by decide) 7 (.sib 12 (some 0) 2 (.d8 0xc)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem step3db8 (h : CertCursor moreCode origin s 0x3db8) :
    ∃ t, CertCursor moreCode origin t 0x3dbf ∧
      gpr t = setReg (gpr s) 0 (0x1009e7770) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3dbf
    (lea_r64_effect_step 0x100003db8 0x48 (by decide) 0 (.rip 0x9e39b1) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100003db8 0x48 (by decide) 0 (.rip 0x9e39b1) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem step3dbf (h : CertCursor moreCode origin s 0x3dbf) :
    ∃ t, CertCursor moreCode origin t 0x3dc2 ∧
      gpr t = setReg (gpr s) 7 (gpr s 7 + gpr s 0) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3dc2
    (add_r64_r64_effect_step 0x100003dbf 0x48 0xc7 (by decide) (by decide))
    (add_r64_r64_effect_exact 0x100003dbf 0x48 0xc7 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.flags,.rip]; simp; exact ne) rfl

theorem step3dc2 (h : CertCursor moreCode origin s 0x3dc2) :
    ∃ t, CertCursor moreCode origin t 0x3dc9 ∧
      gpr t = setReg (gpr s) 6 (0x1000276e3) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3dc9
    (lea_r64_effect_step 0x100003dc2 0x48 (by decide) 6 (.rip 0x2391a) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100003dc2 0x48 (by decide) 6 (.rip 0x2391a) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem step3dc9 [DataModel σ] [StackModel σ] (h : Binary.Site moreCode s 0x3dc9)
    (w : DataWritable s (pushAddr s) 8) : ∃ t, Pushed s t 0xe0 (pcAt 0x3dce) ∧ CertStep s t :=
  Checked.direct h w 0xe0 0x3dce 0xffffc312 rfl rfl rfl rfl (by decide)

theorem step3dce (h : CertCursor moreCode origin s 0x3dce) :
    ∃ t, CertCursor moreCode origin t 0x3dd0 ∧
      gpr t = gpr s ∧
      cond t 5 = !(dword s 0 == 0) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3dd0
    (test_r32_r32_effect_step 0x100003dce 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x100003dce 0xc0 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((dword s 0 &&& dword s 0) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_5,f,BitVec.and_self]

theorem step3dd0 [DataModel σ] (h : CertCursor moreCode origin s 0x3dd0) :
    ∃ t, CertCursor moreCode origin t (if cond s 5 then 0x3fa9 else 0x3dd6) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 5 then 0x3fa9 else 0x3dd6)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100003dd0)
      (jcc_rel32_effect_step 0x100003dd0 5 0x1d3) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100003dd0)
      (jcc_rel32_effect_exact 0x100003dd0 5 0x1d3) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0x3fa9 else pcAt 0x3dd6) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem step3dd6 [DataModel σ] (h : CertCursor moreCode origin s 0x3dd6) (rd : DataReadable s (gpr s 5 + (-180#64)) 4) :
    ∃ t, CertCursor moreCode origin t 0x3ddc ∧
      gpr t = setReg (gpr s) 7 ((memLoad s.external (gpr s 5 + (-180#64)) 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3ddc
    (mov_r32_m32_low_effect_step_data 0x100003dd6 7 (.base 5 (.d32 0xffffff4c)) (by decide) (by decide) (by decide))
    (mov_r32_m32_low_effect_exact_data 0x100003dd6 7 (.base 5 (.d32 0xffffff4c)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem step3ddc (h : CertCursor moreCode origin s 0x3ddc) :
    ∃ t, CertCursor moreCode origin t 0x3de3 ∧
      gpr t = setReg (gpr s) 6 (0x10002745f) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3de3
    (lea_r64_effect_step 0x100003ddc 0x48 (by decide) 6 (.rip 0x2367c) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100003ddc 0x48 (by decide) 6 (.rip 0x2367c) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem step3de3 (h : CertCursor moreCode origin s 0x3de3) :
    ∃ t, CertCursor moreCode origin t 0x3dea ∧
      gpr t = setReg (gpr s) 2 ((gpr s 5 + (-480#64))) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3dea
    (lea_r64_effect_step 0x100003de3 0x48 (by decide) 2 (.base 5 (.d32 0xfffffe20)) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100003de3 0x48 (by decide) 2 (.base 5 (.d32 0xfffffe20)) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem step3dea [DataModel σ] [StackModel σ] (h : Binary.Site moreCode s 0x3dea)
    (w : DataWritable s (pushAddr s) 8) : ∃ t, Pushed s t 0x472c (pcAt 0x3def) ∧ CertStep s t :=
  Checked.direct h w 0x472c 0x3def 0x93d rfl rfl rfl rfl (by decide)

theorem step3def (h : CertCursor moreCode origin s 0x3def) :
    ∃ t, CertCursor moreCode origin t 0x3df1 ∧
      gpr t = setReg (gpr s) 1 ((dword s 0).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3df1
    (mov_r32_r32_effect_step 0x100003def 0xc1 (by decide))
    (mov_r32_r32_effect_exact 0x100003def 0xc1 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem step3df1 (h : CertCursor moreCode origin s 0x3df1) :
    ∃ t, CertCursor moreCode origin t 0x3df3 ∧
      gpr t = setReg (gpr s) 0 ((dword s 0 ^^^ dword s 0).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3df3
    (xor_r32_r32_effect_step 0x100003df1 0xc0 (by decide))
    (xor_r32_r32_effect_exact 0x100003df1 0xc0 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem step3df3 (h : CertCursor moreCode origin s 0x3df3) :
    ∃ t, CertCursor moreCode origin t 0x3df5 ∧
      gpr t = gpr s ∧
      cond t 5 = !(dword s 1 == 0) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3df5
    (test_r32_r32_effect_step 0x100003df3 0xc9 (by decide))
    (test_r32_r32_effect_exact 0x100003df3 0xc9 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((dword s 1 &&& dword s 1) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_5,f,BitVec.and_self]

theorem step3df5 (h : CertCursor moreCode origin s 0x3df5) :
    ∃ t, CertCursor moreCode origin t 0x3df8 ∧
      gpr t = setReg (gpr s) 0 (mergeGPR 8 (if cond s 5 then 1 else 0) (gpr s 0)) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3df8
    (X86Proofs.Lift.StepEffect.atFlags fun c => (setcc_r8_effect_step 0x100003df5 5 0xc0 (by decide) (by decide) c))
    (X86Proofs.Lift.StepExact.atFlags fun c => (setcc_r8_effect_exact 0x100003df5 5 0xc0 (by decide) (by decide) c))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem step3df8 [DataModel σ] [StackModel σ] (h : CertCursor moreCode origin s 0x3df8) :
    ∃ t, CertCursor moreCode origin t 0x3e36 ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h 0x3e36
    (jmp_rel8_effect_step_data 0x100003df8 0x3c (Nat.lt_of_lt_of_le (by decide) h.wide))
    (jmp_rel8_effect_exact_data 0x100003df8 0x3c (Nat.lt_of_lt_of_le (by decide) h.wide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem step3dfa (h : CertCursor moreCode origin s 0x3dfa) :
    ∃ t, CertCursor moreCode origin t 0x3dfc ∧
      gpr t = setReg (gpr s) 6 ((dword s 6 ^^^ dword s 6).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3dfc
    (xor_r32_r32_effect_step 0x100003dfa 0xf6 (by decide))
    (xor_r32_r32_effect_exact 0x100003dfa 0xf6 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.flags,.rip]; simp; exact ne) rfl

theorem step3dfc [DataModel σ] [StackModel σ] (h : CertCursor moreCode origin s 0x3dfc) :
    ∃ t, CertCursor moreCode origin t 0x3e1f ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h 0x3e1f
    (jmp_rel8_effect_step_data 0x100003dfc 0x21 (Nat.lt_of_lt_of_le (by decide) h.wide))
    (jmp_rel8_effect_exact_data 0x100003dfc 0x21 (Nat.lt_of_lt_of_le (by decide) h.wide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem step3dfe (h : CertCursor moreCode origin s 0x3dfe) :
    ∃ t, CertCursor moreCode origin t 0x3e03 ∧
      gpr t = setReg (gpr s) 6 (((0x1 : BitVec 32)).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3e03
    (mov_r32_imm32_effect_step 0x100003dfe 0xbe (by decide) 0x1)
    (mov_r32_imm32_effect_exact 0x100003dfe 0xbe (by decide) 0x1)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem step3e03 [DataModel σ] [StackModel σ] (h : CertCursor moreCode origin s 0x3e03) :
    ∃ t, CertCursor moreCode origin t 0x3e1f ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h 0x3e1f
    (jmp_rel8_effect_step_data 0x100003e03 0x1a (Nat.lt_of_lt_of_le (by decide) h.wide))
    (jmp_rel8_effect_exact_data 0x100003e03 0x1a (Nat.lt_of_lt_of_le (by decide) h.wide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem step3e05 (h : CertCursor moreCode origin s 0x3e05) :
    ∃ t, CertCursor moreCode origin t 0x3e0a ∧
      gpr t = setReg (gpr s) 6 (((0x2 : BitVec 32)).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3e0a
    (mov_r32_imm32_effect_step 0x100003e05 0xbe (by decide) 0x2)
    (mov_r32_imm32_effect_exact 0x100003e05 0xbe (by decide) 0x2)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem step3e0a [DataModel σ] [StackModel σ] (h : CertCursor moreCode origin s 0x3e0a) :
    ∃ t, CertCursor moreCode origin t 0x3e1f ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h 0x3e1f
    (jmp_rel8_effect_step_data 0x100003e0a 0x13 (Nat.lt_of_lt_of_le (by decide) h.wide))
    (jmp_rel8_effect_exact_data 0x100003e0a 0x13 (Nat.lt_of_lt_of_le (by decide) h.wide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem step3e0c (h : CertCursor moreCode origin s 0x3e0c) :
    ∃ t, CertCursor moreCode origin t 0x3e11 ∧
      gpr t = setReg (gpr s) 6 (((0x3 : BitVec 32)).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3e11
    (mov_r32_imm32_effect_step 0x100003e0c 0xbe (by decide) 0x3)
    (mov_r32_imm32_effect_exact 0x100003e0c 0xbe (by decide) 0x3)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem step3e11 [DataModel σ] [StackModel σ] (h : CertCursor moreCode origin s 0x3e11) :
    ∃ t, CertCursor moreCode origin t 0x3e1f ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h 0x3e1f
    (jmp_rel8_effect_step_data 0x100003e11 0xc (Nat.lt_of_lt_of_le (by decide) h.wide))
    (jmp_rel8_effect_exact_data 0x100003e11 0xc (Nat.lt_of_lt_of_le (by decide) h.wide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem step3e13 (h : CertCursor moreCode origin s 0x3e13) :
    ∃ t, CertCursor moreCode origin t 0x3e18 ∧
      gpr t = setReg (gpr s) 6 (((0x4 : BitVec 32)).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3e18
    (mov_r32_imm32_effect_step 0x100003e13 0xbe (by decide) 0x4)
    (mov_r32_imm32_effect_exact 0x100003e13 0xbe (by decide) 0x4)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem step3e18 [DataModel σ] [StackModel σ] (h : CertCursor moreCode origin s 0x3e18) :
    ∃ t, CertCursor moreCode origin t 0x3e1f ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h 0x3e1f
    (jmp_rel8_effect_step_data 0x100003e18 0x5 (Nat.lt_of_lt_of_le (by decide) h.wide))
    (jmp_rel8_effect_exact_data 0x100003e18 0x5 (Nat.lt_of_lt_of_le (by decide) h.wide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem step3e1a (h : CertCursor moreCode origin s 0x3e1a) :
    ∃ t, CertCursor moreCode origin t 0x3e1f ∧
      gpr t = setReg (gpr s) 6 (((0x5 : BitVec 32)).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3e1f
    (mov_r32_imm32_effect_step 0x100003e1a 0xbe (by decide) 0x5)
    (mov_r32_imm32_effect_exact 0x100003e1a 0xbe (by decide) 0x5)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem step3e1f (h : CertCursor moreCode origin s 0x3e1f) :
    ∃ t, CertCursor moreCode origin t 0x3e26 ∧
      gpr t = setReg (gpr s) 7 ((gpr s 5 + (-480#64))) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3e26
    (lea_r64_effect_step 0x100003e1f 0x48 (by decide) 7 (.base 5 (.d32 0xfffffe20)) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100003e1f 0x48 (by decide) 7 (.base 5 (.d32 0xfffffe20)) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem step3e26 [DataModel σ] (h : CertCursor moreCode origin s 0x3e26) (rd : DataReadable s (gpr s 5 + (-128#64)) 8) :
    ∃ t, CertCursor moreCode origin t 0x3e2a ∧
      gpr t = setReg (gpr s) 2 (memLoad s.external (gpr s 5 + (-128#64)) 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3e2a
    (mov_r64_m64_effect_step_data 0x100003e26 0x48 (by decide) 2 (.base 5 (.d8 0x80)) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x100003e26 0x48 (by decide) 2 (.base 5 (.d8 0x80)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem step3e2a [DataModel σ] (h : CertCursor moreCode origin s 0x3e2a) (rd : DataReadable s (gpr s 5 + (-136#64)) 8) :
    ∃ t, CertCursor moreCode origin t 0x3e31 ∧
      gpr t = setReg (gpr s) 1 (memLoad s.external (gpr s 5 + (-136#64)) 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3e31
    (mov_r64_m64_effect_step_data 0x100003e2a 0x48 (by decide) 1 (.base 5 (.d32 0xffffff78)) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x100003e2a 0x48 (by decide) 1 (.base 5 (.d32 0xffffff78)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem step3e31 [DataModel σ] [StackModel σ] (h : Binary.Site moreCode s 0x3e31)
    (w : DataWritable s (pushAddr s) 8) : ∃ t, Pushed s t 0x48b6 (pcAt 0x3e36) ∧ CertStep s t :=
  Checked.direct h w 0x48b6 0x3e36 0xa80 rfl rfl rfl rfl (by decide)

theorem step3e36 (h : CertCursor moreCode origin s 0x3e36) :
    ∃ t, CertCursor moreCode origin t 0x3e38 ∧
      gpr t = gpr s ∧
      cond t 4 = (dword s 0 == 0) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3e38
    (test_r32_r32_effect_step 0x100003e36 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x100003e36 0xc0 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((dword s 0 &&& dword s 0) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,f,BitVec.and_self]

theorem step3e38 [DataModel σ] (h : CertCursor moreCode origin s 0x3e38) :
    ∃ t, CertCursor moreCode origin t (if cond s 4 then 0x3fa9 else 0x3e3e) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 4 then 0x3fa9 else 0x3e3e)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100003e38)
      (jcc_rel32_effect_step 0x100003e38 4 0x16b) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100003e38)
      (jcc_rel32_effect_exact 0x100003e38 4 0x16b) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x3fa9 else pcAt 0x3e3e) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked.ProjectItem
