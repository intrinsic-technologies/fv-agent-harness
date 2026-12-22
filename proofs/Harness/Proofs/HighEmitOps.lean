import Harness.Proofs.HighResponseFrame
import Harness.Proofs.ProcessService.HighHistoryFrame

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

namespace JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open _root_.JobChannel.Harness

open Transport (CertCursor CertStep certExec)

variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u origin : X86.State σ}

theorem x3e80 [DataModel σ] (h : CertCursor emitCode origin s 0x3e80) (rd : DataReadable s (gpr s 5 + (-480#64)) 4) :
    ∃ t, CertCursor emitCode origin t 0x3e86 ∧
      gpr t = setReg (gpr s) 0 ((memLoad s.external (gpr s 5 + (-480#64)) 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3e86
    (mov_r32_m32_low_effect_step_data 0x100003e80 0 (.base 5 (.d32 0xfffffe20)) (by decide) (by decide) (by decide))
    (mov_r32_m32_low_effect_exact_data 0x100003e80 0 (.base 5 (.d32 0xfffffe20)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem x3e86 (h : CertCursor emitCode origin s 0x3e86) :
    ∃ t, CertCursor emitCode origin t 0x3e88 ∧
      gpr t = gpr s ∧
      cond t 4 = (dword s 0 == 0) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3e88
    (test_r32_r32_effect_step 0x100003e86 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x100003e86 0xc0 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((dword s 0 &&& dword s 0) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,f,BitVec.and_self]

theorem x3e88 [DataModel σ] (h : CertCursor emitCode origin s 0x3e88) :
    ∃ t, CertCursor emitCode origin t (if cond s 4 then 0x3fa9 else 0x3e8e) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 4 then 0x3fa9 else 0x3e8e)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100003e88)
      (jcc_rel32_effect_step 0x100003e88 4 0x11b) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100003e88)
      (jcc_rel32_effect_exact 0x100003e88 4 0x11b) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x3fa9 else pcAt 0x3e8e) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x3e8e [DataModel σ] (h : CertCursor emitCode origin s 0x3e8e) (rd : DataReadable s (gpr s 5 + (-120#64)) 8) :
    ∃ t, CertCursor emitCode origin t 0x3e92 ∧
      gpr t = setReg (gpr s) 15 (memLoad s.external (gpr s 5 + (-120#64)) 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3e92
    (mov_r64_m64_effect_step_data 0x100003e8e 0x4c (by decide) 7 (.base 5 (.d8 0x88)) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x100003e8e 0x4c (by decide) 7 (.base 5 (.d8 0x88)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 15) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 15,.rip]; simp; exact ne) rfl

theorem x3e92 [DataModel σ] (h : Binary.Site emitCode s 0x3e92)
    (w : DataWritable s (gpr s 15 + 0) 1) :
    ∃ t, PutBlock s t 0x3e95 (gpr s 15 + 0) ((gpr s 0).setWidth 8) := by
  refine putBlock (n := 8) h 0x3e95 w ((gpr s 0).setWidth 8)
    (mov_m8_r8_rex_effect_step_data 0x100003e92 0x41 (by decide) 0 (.base 15 .none) (by decide) (by decide) (by decide))
    (mov_m8_r8_rex_effect_exact_data 0x100003e92 0x41 (by decide) 0 (.base 15 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM8R8Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM8R8Effect]) rfl)

theorem x3e95 (h : CertCursor emitCode origin s 0x3e95) :
    ∃ t, CertCursor emitCode origin t 0x3e98 ∧
      gpr t = setReg (gpr s) 15 (gpr s 15 + 1) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3e98
    (inc_r64_effect_step 0x100003e95 0x49 0xc7 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x100003e95 0x49 0xc7 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 15) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 15,.flags,.rip]; simp; exact ne) rfl

theorem x3e98 (h : CertCursor emitCode origin s 0x3e98) :
    ∃ t, CertCursor emitCode origin t 0x3e9b ∧
      gpr t = setReg (gpr s) 13 ((dword s 13 ^^^ dword s 13).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3e9b
    (xor_r32_r32_rex_effect_step 0x100003e98 0x45 0xed (by decide) (by decide))
    (xor_r32_r32_rex_effect_exact 0x100003e98 0x45 0xed (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 13) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 13,.flags,.rip]; simp; exact ne) rfl

theorem x3e9b (h : CertCursor emitCode origin s 0x3e9b) :
    ∃ t, CertCursor emitCode origin t 0x3ea3 ∧
      gpr t = setReg (gpr s) 1 (((gpr s 13 <<< (2 : Nat)) + 0x0)) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3ea3
    (lea_r64_effect_step 0x100003e9b 0x4a (by decide) 1 (.abs (some 13) 2 0x0) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100003e9b 0x4a (by decide) 1 (.abs (some 13) 2 0x0) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem x3ea3 (h : CertCursor emitCode origin s 0x3ea3) :
    ∃ t, CertCursor emitCode origin t 0x3ea6 ∧
      gpr t = setReg (gpr s) 1 (gpr s 1 + gpr s 13) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3ea6
    (add_r64_r64_effect_step 0x100003ea3 0x4c 0xe9 (by decide) (by decide))
    (add_r64_r64_effect_exact 0x100003ea3 0x4c 0xe9 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl

theorem x3ea6 [DataModel σ] (h : CertCursor emitCode origin s 0x3ea6) (rd : DataReadable s (gpr s 5 + (gpr s 1 <<< (2 : Nat)) + (-472#64)) 1) :
    ∃ t, CertCursor emitCode origin t 0x3ead ∧
      gpr t = setReg (gpr s) 0 (mergeGPR 8 (memLoad s.external (gpr s 5 + (gpr s 1 <<< (2 : Nat)) + (-472#64)) 8) (gpr s 0)) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3ead
    (mov_r8_m8_effect_step_data 0x100003ea6 0 (by decide) (.sib 5 (some 1) 2 (.d32 0xfffffe28)) (by decide) (by decide) (by decide))
    (mov_r8_m8_effect_exact_data 0x100003ea6 0 (by decide) (.sib 5 (some 1) 2 (.d32 0xfffffe28)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem x3ead [DataModel σ] (h : Binary.Site emitCode s 0x3ead)
    (w : DataWritable s (gpr s 15 + 0) 1) :
    ∃ t, PutBlock s t 0x3eb0 (gpr s 15 + 0) ((gpr s 0).setWidth 8) := by
  refine putBlock (n := 8) h 0x3eb0 w ((gpr s 0).setWidth 8)
    (mov_m8_r8_rex_effect_step_data 0x100003ead 0x41 (by decide) 0 (.base 15 .none) (by decide) (by decide) (by decide))
    (mov_m8_r8_rex_effect_exact_data 0x100003ead 0x41 (by decide) 0 (.base 15 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM8R8Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM8R8Effect]) rfl)

theorem x3eb0 [DataModel σ] (h : Binary.Site emitCode s 0x3eb0)
    (w : DataWritable s (gpr s 5 + (-48#64)) 8) :
    ∃ t, PutBlock s t 0x3eb4 (gpr s 5 + (-48#64)) (gpr s 1) := by
  refine putBlock (n := 64) h 0x3eb4 w (gpr s 1)
    (mov_m64_r64_effect_step_data 0x100003eb0 0x48 (by decide) 1 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x100003eb0 0x48 (by decide) 1 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM64R64Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM64R64Effect]) rfl)

theorem x3eb4 [DataModel σ] (h : CertCursor emitCode origin s 0x3eb4) (rd : DataReadable s (gpr s 5 + (gpr s 1 <<< (2 : Nat)) + (-468#64)) 4) :
    ∃ t, CertCursor emitCode origin t 0x3ebc ∧
      gpr t = gpr s ∧
      cond t 4 = (memLoad s.external (gpr s 5 + (gpr s 1 <<< (2 : Nat)) + (-468#64)) 32 == (0x0 : BitVec 32)) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3ebc
    (cmp_m32_imm8_effect_step_data 0x100003eb4 (.sib 5 (some 1) 2 (.d32 0xfffffe2c)) (by decide) (by decide) (by decide) 0x0)
    (cmp_m32_imm8_effect_exact_data 0x100003eb4 (.sib 5 (some 1) 2 (.d32 0xfffffe2c)) (by decide) (by decide) (by decide) 0x0)
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (memLoad s.external (gpr s 5 + (gpr s 1 <<< (2 : Nat)) + (-468#64)) 32) ((0x0 : BitVec 32)) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF]

theorem x3ebc [DataModel σ] (h : CertCursor emitCode origin s 0x3ebc) :
    ∃ t, CertCursor emitCode origin t (if cond s 4 then 0x3f05 else 0x3ebe) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 4 then 0x3f05 else 0x3ebe)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100003ebc)
      (jcc_rel8_effect_step 0x100003ebc 4 0x47) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100003ebc)
      (jcc_rel8_effect_exact 0x100003ebc 4 0x47) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x3f05 else pcAt 0x3ebe) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x3ebe [DataModel σ] (h : CertCursor emitCode origin s 0x3ebe) (rd : DataReadable s (gpr s 5 + (-48#64)) 8) :
    ∃ t, CertCursor emitCode origin t 0x3ec2 ∧
      gpr t = setReg (gpr s) 0 (memLoad s.external (gpr s 5 + (-48#64)) 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3ec2
    (mov_r64_m64_effect_step_data 0x100003ebe 0x48 (by decide) 0 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x100003ebe 0x48 (by decide) 0 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem x3ec2 (h : CertCursor emitCode origin s 0x3ec2) :
    ∃ t, CertCursor emitCode origin t 0x3eca ∧
      gpr t = setReg (gpr s) 14 (((gpr s 0 <<< (2 : Nat)) + (-468#64))) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3eca
    (lea_r64_effect_step 0x100003ec2 0x4c (by decide) 6 (.abs (some 0) 2 0xfffffe2c) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100003ec2 0x4c (by decide) 6 (.abs (some 0) 2 0xfffffe2c) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 14) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 14,.rip]; simp; exact ne) rfl

theorem x3eca (h : CertCursor emitCode origin s 0x3eca) :
    ∃ t, CertCursor emitCode origin t 0x3ecd ∧
      gpr t = setReg (gpr s) 14 (gpr s 14 + gpr s 5) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3ecd
    (add_r64_r64_effect_step 0x100003eca 0x49 0xee (by decide) (by decide))
    (add_r64_r64_effect_exact 0x100003eca 0x49 0xee (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 14) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 14,.flags,.rip]; simp; exact ne) rfl

theorem x3ecd [DataModel σ] (h : CertCursor emitCode origin s 0x3ecd) (rd : DataReadable s (gpr s 14 + 0x8) 1) :
    ∃ t, CertCursor emitCode origin t 0x3ed1 ∧
      gpr t = setReg (gpr s) 0 (mergeGPR 8 (memLoad s.external (gpr s 14 + 0x8) 8) (gpr s 0)) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3ed1
    (mov_r8_m8_rex_effect_step_data 0x100003ecd 0x41 (by decide) 0 (.base 14 (.d8 0x8)) (by decide) (by decide) (by decide))
    (mov_r8_m8_rex_effect_exact_data 0x100003ecd 0x41 (by decide) 0 (.base 14 (.d8 0x8)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem x3ed1 (h : CertCursor emitCode origin s 0x3ed1) :
    ∃ t, CertCursor emitCode origin t 0x3ed5 ∧
      gpr t = setReg (gpr s) 7 ((gpr s 15 + 0x2)) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3ed5
    (lea_r64_effect_step 0x100003ed1 0x49 (by decide) 7 (.base 15 (.d8 0x2)) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100003ed1 0x49 (by decide) 7 (.base 15 (.d8 0x2)) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem x3ed5 [DataModel σ] (h : Binary.Site emitCode s 0x3ed5)
    (w : DataWritable s (gpr s 15 + 0x1) 1) :
    ∃ t, PutBlock s t 0x3ed9 (gpr s 15 + 0x1) ((gpr s 0).setWidth 8) := by
  refine putBlock (n := 8) h 0x3ed9 w ((gpr s 0).setWidth 8)
    (mov_m8_r8_rex_effect_step_data 0x100003ed5 0x41 (by decide) 0 (.base 15 (.d8 0x1)) (by decide) (by decide) (by decide))
    (mov_m8_r8_rex_effect_exact_data 0x100003ed5 0x41 (by decide) 0 (.base 15 (.d8 0x1)) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM8R8Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM8R8Effect]) rfl)

theorem x3ed9 [DataModel σ] (h : CertCursor emitCode origin s 0x3ed9) (rd : DataReadable s (gpr s 14 + 0) 4) :
    ∃ t, CertCursor emitCode origin t 0x3edc ∧
      gpr t = setReg (gpr s) 0 ((memLoad s.external (gpr s 14 + 0) 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3edc
    (mov_r32_m32_effect_step_data 0x100003ed9 0x41 (by decide) 0 (.base 14 .none) (by decide) (by decide) (by decide))
    (mov_r32_m32_effect_exact_data 0x100003ed9 0x41 (by decide) 0 (.base 14 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem x3edc (h : CertCursor emitCode origin s 0x3edc) :
    ∃ t, CertCursor emitCode origin t 0x3ee0 ∧
      gpr t = setReg (gpr s) 0 ((gpr s 0 + (gpr s 0 <<< (2 : Nat)) + 0)) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3ee0
    (lea_r64_effect_step 0x100003edc 0x48 (by decide) 0 (.sib 0 (some 0) 2 .none) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100003edc 0x48 (by decide) 0 (.sib 0 (some 0) 2 .none) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem x3ee0 [DataModel σ] (h : CertCursor emitCode origin s 0x3ee0) (rd : DataReadable s (gpr s 12 + (gpr s 0 <<< (2 : Nat)) + 0xc) 4) :
    ∃ t, CertCursor emitCode origin t 0x3ee5 ∧
      gpr t = setReg (gpr s) 6 ((memLoad s.external (gpr s 12 + (gpr s 0 <<< (2 : Nat)) + 0xc) 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3ee5
    (mov_r32_m32_effect_step_data 0x100003ee0 0x41 (by decide) 6 (.sib 12 (some 0) 2 (.d8 0xc)) (by decide) (by decide) (by decide))
    (mov_r32_m32_effect_exact_data 0x100003ee0 0x41 (by decide) 6 (.sib 12 (some 0) 2 (.d8 0xc)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem x3ee5 (h : CertCursor emitCode origin s 0x3ee5) :
    ∃ t, CertCursor emitCode origin t 0x3eec ∧
      gpr t = setReg (gpr s) 0 (0x1009e7770) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3eec
    (lea_r64_effect_step 0x100003ee5 0x48 (by decide) 0 (.rip 0x9e3884) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100003ee5 0x48 (by decide) 0 (.rip 0x9e3884) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem x3eec (h : CertCursor emitCode origin s 0x3eec) :
    ∃ t, CertCursor emitCode origin t 0x3eef ∧
      gpr t = setReg (gpr s) 6 (gpr s 6 + gpr s 0) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3eef
    (add_r64_r64_effect_step 0x100003eec 0x48 0xc6 (by decide) (by decide))
    (add_r64_r64_effect_exact 0x100003eec 0x48 0xc6 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.flags,.rip]; simp; exact ne) rfl

theorem x3eef [DataModel σ] (h : CertCursor emitCode origin s 0x3eef) (rd : DataReadable s (gpr s 14 + 0x8) 4) :
    ∃ t, CertCursor emitCode origin t 0x3ef3 ∧
      gpr t = setReg (gpr s) 2 ((memLoad s.external (gpr s 14 + 0x8) 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3ef3
    (mov_r32_m32_effect_step_data 0x100003eef 0x41 (by decide) 2 (.base 14 (.d8 0x8)) (by decide) (by decide) (by decide))
    (mov_r32_m32_effect_exact_data 0x100003eef 0x41 (by decide) 2 (.base 14 (.d8 0x8)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem x3ef3 [DataModel σ] [StackModel σ] (h : Binary.Site emitCode s 0x3ef3)
    (w : DataWritable s (pushAddr s) 8) : ∃ t, Pushed s t 0x1f (pcAt 0x3ef8) ∧ CertStep s t :=
  Checked.direct h w 0x1f 0x3ef8 0xffffc127 rfl rfl rfl rfl (by decide)

theorem x3ef8 [DataModel σ] (h : CertCursor emitCode origin s 0x3ef8) (rd : DataReadable s (gpr s 14 + 0x8) 4) :
    ∃ t, CertCursor emitCode origin t 0x3efc ∧
      gpr t = setReg (gpr s) 0 ((memLoad s.external (gpr s 14 + 0x8) 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3efc
    (mov_r32_m32_effect_step_data 0x100003ef8 0x41 (by decide) 0 (.base 14 (.d8 0x8)) (by decide) (by decide) (by decide))
    (mov_r32_m32_effect_exact_data 0x100003ef8 0x41 (by decide) 0 (.base 14 (.d8 0x8)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem x3efc (h : CertCursor emitCode origin s 0x3efc) :
    ∃ t, CertCursor emitCode origin t 0x3eff ∧
      gpr t = setReg (gpr s) 15 (gpr s 15 + gpr s 0) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3eff
    (add_r64_r64_effect_step 0x100003efc 0x49 0xc7 (by decide) (by decide))
    (add_r64_r64_effect_exact 0x100003efc 0x49 0xc7 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 15) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 15,.flags,.rip]; simp; exact ne) rfl

theorem x3eff (h : CertCursor emitCode origin s 0x3eff) :
    ∃ t, CertCursor emitCode origin t 0x3f03 ∧
      gpr t = setReg (gpr s) 15 (gpr s 15 + 0x2) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3f03
    (add_r64_imm8_effect_step 0x100003eff 0x49 0xc7 0x2 (by decide) (by decide) (by decide))
    (add_r64_imm8_effect_exact 0x100003eff 0x49 0xc7 0x2 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 15) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 15,.flags,.rip]; simp; exact ne) rfl

theorem x3f03 [DataModel σ] [StackModel σ] (h : CertCursor emitCode origin s 0x3f03) :
    ∃ t, CertCursor emitCode origin t 0x3f08 ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h 0x3f08
    (jmp_rel8_effect_step_data 0x100003f03 0x3 (Nat.lt_of_lt_of_le (by decide) h.wide))
    (jmp_rel8_effect_exact_data 0x100003f03 0x3 (Nat.lt_of_lt_of_le (by decide) h.wide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x3f05 (h : CertCursor emitCode origin s 0x3f05) :
    ∃ t, CertCursor emitCode origin t 0x3f08 ∧
      gpr t = setReg (gpr s) 15 (gpr s 15 + 1) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3f08
    (inc_r64_effect_step 0x100003f05 0x49 0xc7 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x100003f05 0x49 0xc7 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 15) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 15,.flags,.rip]; simp; exact ne) rfl

theorem x3f08 [DataModel σ] (h : CertCursor emitCode origin s 0x3f08) (rd : DataReadable s (gpr s 5 + (-48#64)) 8) :
    ∃ t, CertCursor emitCode origin t 0x3f0c ∧
      gpr t = setReg (gpr s) 0 (memLoad s.external (gpr s 5 + (-48#64)) 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3f0c
    (mov_r64_m64_effect_step_data 0x100003f08 0x48 (by decide) 0 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x100003f08 0x48 (by decide) 0 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem x3f0c (h : CertCursor emitCode origin s 0x3f0c) :
    ∃ t, CertCursor emitCode origin t 0x3f14 ∧
      gpr t = setReg (gpr s) 14 (((gpr s 0 <<< (2 : Nat)) + (-456#64))) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3f14
    (lea_r64_effect_step 0x100003f0c 0x4c (by decide) 6 (.abs (some 0) 2 0xfffffe38) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100003f0c 0x4c (by decide) 6 (.abs (some 0) 2 0xfffffe38) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 14) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 14,.rip]; simp; exact ne) rfl

theorem x3f14 (h : CertCursor emitCode origin s 0x3f14) :
    ∃ t, CertCursor emitCode origin t 0x3f17 ∧
      gpr t = setReg (gpr s) 14 (gpr s 14 + gpr s 5) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3f17
    (add_r64_r64_effect_step 0x100003f14 0x49 0xee (by decide) (by decide))
    (add_r64_r64_effect_exact 0x100003f14 0x49 0xee (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 14) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 14,.flags,.rip]; simp; exact ne) rfl

theorem x3f17 (h : CertCursor emitCode origin s 0x3f17) :
    ∃ t, CertCursor emitCode origin t 0x3f19 ∧
      gpr t = setReg (gpr s) 1 ((dword s 1 ^^^ dword s 1).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3f19
    (xor_r32_r32_effect_step 0x100003f17 0xc9 (by decide))
    (xor_r32_r32_effect_exact 0x100003f17 0xc9 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl

theorem x3f19 [DataModel σ] (h : CertCursor emitCode origin s 0x3f19) (rd : DataReadable s (gpr s 14 + 0) 4) :
    ∃ t, CertCursor emitCode origin t 0x3f1c ∧
      gpr t = setReg (gpr s) 0 ((memLoad s.external (gpr s 14 + 0) 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3f1c
    (mov_r32_m32_effect_step_data 0x100003f19 0x41 (by decide) 0 (.base 14 .none) (by decide) (by decide) (by decide))
    (mov_r32_m32_effect_exact_data 0x100003f19 0x41 (by decide) 0 (.base 14 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem x3f1c (h : CertCursor emitCode origin s 0x3f1c) :
    ∃ t, CertCursor emitCode origin t 0x3f1e ∧
      gpr t = setReg (gpr s) 0 ((dword s 0 >>> (shiftCount 32 (octet s 1))).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3f1e
    (shr_r32_cl_effect_step 0x100003f1c 0xe8 (by decide) (by decide))
    (shr_r32_cl_effect_exact 0x100003f1c 0xe8 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem x3f1e [DataModel σ] (h : Binary.Site emitCode s 0x3f1e)
    (w : DataWritable s (gpr s 15 + 0) 1) :
    ∃ t, PutBlock s t 0x3f21 (gpr s 15 + 0) ((gpr s 0).setWidth 8) := by
  refine putBlock (n := 8) h 0x3f21 w ((gpr s 0).setWidth 8)
    (mov_m8_r8_rex_effect_step_data 0x100003f1e 0x41 (by decide) 0 (.base 15 .none) (by decide) (by decide) (by decide))
    (mov_m8_r8_rex_effect_exact_data 0x100003f1e 0x41 (by decide) 0 (.base 15 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM8R8Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM8R8Effect]) rfl)

theorem x3f21 (h : CertCursor emitCode origin s 0x3f21) :
    ∃ t, CertCursor emitCode origin t 0x3f24 ∧
      gpr t = setReg (gpr s) 15 (gpr s 15 + 1) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3f24
    (inc_r64_effect_step 0x100003f21 0x49 0xc7 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x100003f21 0x49 0xc7 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 15) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 15,.flags,.rip]; simp; exact ne) rfl

theorem x3f24 (h : CertCursor emitCode origin s 0x3f24) :
    ∃ t, CertCursor emitCode origin t 0x3f27 ∧
      gpr t = setReg (gpr s) 1 ((dword s 1 + 0x8).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3f27
    (add_r32_imm8_effect_step 0x100003f24 0xc1 0x8 (by decide) (by decide))
    (add_r32_imm8_effect_exact 0x100003f24 0xc1 0x8 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl

theorem x3f27 (h : CertCursor emitCode origin s 0x3f27) :
    ∃ t, CertCursor emitCode origin t 0x3f2a ∧
      gpr t = gpr s ∧
      cond t 5 = !(dword s 1 == (0x20 : BitVec 32)) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3f2a
    (cmp_r32_imm8_effect_step 0x100003f27 0xf9 0x20 (by decide) (by decide))
    (cmp_r32_imm8_effect_exact 0x100003f27 0xf9 0x20 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 1) ((0x20 : BitVec 32)) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

theorem x3f2a [DataModel σ] (h : CertCursor emitCode origin s 0x3f2a) :
    ∃ t, CertCursor emitCode origin t (if cond s 5 then 0x3f19 else 0x3f2c) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 5 then 0x3f19 else 0x3f2c)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100003f2a)
      (jcc_rel8_effect_step 0x100003f2a 5 0xed) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100003f2a)
      (jcc_rel8_effect_exact 0x100003f2a 5 0xed) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0x3f19 else pcAt 0x3f2c) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x3f2c [DataModel σ] (h : CertCursor emitCode origin s 0x3f2c) (rd : DataReadable s (gpr s 5 + (-48#64)) 8) :
    ∃ t, CertCursor emitCode origin t 0x3f30 ∧
      gpr t = setReg (gpr s) 0 (memLoad s.external (gpr s 5 + (-48#64)) 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3f30
    (mov_r64_m64_effect_step_data 0x100003f2c 0x48 (by decide) 0 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x100003f2c 0x48 (by decide) 0 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem x3f30 [DataModel σ] (h : CertCursor emitCode origin s 0x3f30) (rd : DataReadable s (gpr s 5 + (gpr s 0 <<< (2 : Nat)) + (-464#64)) 4) :
    ∃ t, CertCursor emitCode origin t 0x3f37 ∧
      gpr t = setReg (gpr s) 0 ((memLoad s.external (gpr s 5 + (gpr s 0 <<< (2 : Nat)) + (-464#64)) 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3f37
    (mov_r32_m32_low_effect_step_data 0x100003f30 0 (.sib 5 (some 0) 2 (.d32 0xfffffe30)) (by decide) (by decide) (by decide))
    (mov_r32_m32_low_effect_exact_data 0x100003f30 0 (.sib 5 (some 0) 2 (.d32 0xfffffe30)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem x3f37 (h : CertCursor emitCode origin s 0x3f37) :
    ∃ t, CertCursor emitCode origin t 0x3f3b ∧
      gpr t = setReg (gpr s) 0 ((gpr s 0 + (gpr s 0 <<< (2 : Nat)) + 0)) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3f3b
    (lea_r64_effect_step 0x100003f37 0x48 (by decide) 0 (.sib 0 (some 0) 2 .none) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100003f37 0x48 (by decide) 0 (.sib 0 (some 0) 2 .none) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem x3f3b [DataModel σ] (h : CertCursor emitCode origin s 0x3f3b) (rd : DataReadable s (gpr s 12 + (gpr s 0 <<< (2 : Nat)) + 0xc) 4) :
    ∃ t, CertCursor emitCode origin t 0x3f40 ∧
      gpr t = setReg (gpr s) 6 ((memLoad s.external (gpr s 12 + (gpr s 0 <<< (2 : Nat)) + 0xc) 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3f40
    (mov_r32_m32_effect_step_data 0x100003f3b 0x41 (by decide) 6 (.sib 12 (some 0) 2 (.d8 0xc)) (by decide) (by decide) (by decide))
    (mov_r32_m32_effect_exact_data 0x100003f3b 0x41 (by decide) 6 (.sib 12 (some 0) 2 (.d8 0xc)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem x3f40 (h : CertCursor emitCode origin s 0x3f40) :
    ∃ t, CertCursor emitCode origin t 0x3f47 ∧
      gpr t = setReg (gpr s) 0 (0x1009e7770) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3f47
    (lea_r64_effect_step 0x100003f40 0x48 (by decide) 0 (.rip 0x9e3829) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100003f40 0x48 (by decide) 0 (.rip 0x9e3829) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem x3f47 (h : CertCursor emitCode origin s 0x3f47) :
    ∃ t, CertCursor emitCode origin t 0x3f4a ∧
      gpr t = setReg (gpr s) 6 (gpr s 6 + gpr s 0) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3f4a
    (add_r64_r64_effect_step 0x100003f47 0x48 0xc6 (by decide) (by decide))
    (add_r64_r64_effect_exact 0x100003f47 0x48 0xc6 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.flags,.rip]; simp; exact ne) rfl

theorem x3f4a [DataModel σ] (h : CertCursor emitCode origin s 0x3f4a) (rd : DataReadable s (gpr s 14 + 0) 4) :
    ∃ t, CertCursor emitCode origin t 0x3f4d ∧
      gpr t = setReg (gpr s) 2 ((memLoad s.external (gpr s 14 + 0) 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3f4d
    (mov_r32_m32_effect_step_data 0x100003f4a 0x41 (by decide) 2 (.base 14 .none) (by decide) (by decide) (by decide))
    (mov_r32_m32_effect_exact_data 0x100003f4a 0x41 (by decide) 2 (.base 14 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem x3f4d (h : CertCursor emitCode origin s 0x3f4d) :
    ∃ t, CertCursor emitCode origin t 0x3f50 ∧
      gpr t = setReg (gpr s) 7 (gpr s 15) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3f50
    (mov_r64_r64_effect_step 0x100003f4d 0x4c 0xff (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100003f4d 0x4c 0xff (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem x3f50 [DataModel σ] [StackModel σ] (h : Binary.Site emitCode s 0x3f50)
    (w : DataWritable s (pushAddr s) 8) : ∃ t, Pushed s t 0x1f (pcAt 0x3f55) ∧ CertStep s t :=
  Checked.direct h w 0x1f 0x3f55 0xffffc0ca rfl rfl rfl rfl (by decide)

theorem x3f55 [DataModel σ] (h : CertCursor emitCode origin s 0x3f55) (rd : DataReadable s (gpr s 14 + 0) 4) :
    ∃ t, CertCursor emitCode origin t 0x3f58 ∧
      gpr t = setReg (gpr s) 0 ((memLoad s.external (gpr s 14 + 0) 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3f58
    (mov_r32_m32_effect_step_data 0x100003f55 0x41 (by decide) 0 (.base 14 .none) (by decide) (by decide) (by decide))
    (mov_r32_m32_effect_exact_data 0x100003f55 0x41 (by decide) 0 (.base 14 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem x3f58 (h : CertCursor emitCode origin s 0x3f58) :
    ∃ t, CertCursor emitCode origin t 0x3f5b ∧
      gpr t = setReg (gpr s) 0 (gpr s 0 + gpr s 15) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3f5b
    (add_r64_r64_effect_step 0x100003f58 0x4c 0xf8 (by decide) (by decide))
    (add_r64_r64_effect_exact 0x100003f58 0x4c 0xf8 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem x3f5b (h : CertCursor emitCode origin s 0x3f5b) :
    ∃ t, CertCursor emitCode origin t 0x3f5e ∧
      gpr t = setReg (gpr s) 15 (gpr s 0) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3f5e
    (mov_r64_r64_effect_step 0x100003f5b 0x49 0xc7 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100003f5b 0x49 0xc7 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 15) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 15,.rip]; simp; exact ne) rfl

theorem x3f5e (h : CertCursor emitCode origin s 0x3f5e) :
    ∃ t, CertCursor emitCode origin t 0x3f61 ∧
      gpr t = setReg (gpr s) 13 (gpr s 13 + 1) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3f61
    (inc_r64_effect_step 0x100003f5e 0x49 0xc5 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x100003f5e 0x49 0xc5 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 13) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 13,.flags,.rip]; simp; exact ne) rfl

theorem x3f61 [DataModel σ] (h : CertCursor emitCode origin s 0x3f61) (rd : DataReadable s (gpr s 5 + (-480#64)) 4) :
    ∃ t, CertCursor emitCode origin t 0x3f67 ∧
      gpr t = setReg (gpr s) 0 ((memLoad s.external (gpr s 5 + (-480#64)) 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3f67
    (mov_r32_m32_low_effect_step_data 0x100003f61 0 (.base 5 (.d32 0xfffffe20)) (by decide) (by decide) (by decide))
    (mov_r32_m32_low_effect_exact_data 0x100003f61 0 (.base 5 (.d32 0xfffffe20)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem x3f67 (h : CertCursor emitCode origin s 0x3f67) :
    ∃ t, CertCursor emitCode origin t 0x3f6a ∧
      gpr t = gpr s ∧
      cond t 2 = decide ((gpr s 13).toNat < (gpr s 0).toNat) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3f6a
    (cmp_r64_r64_effect_step 0x100003f67 0x49 0xc5 (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x100003f67 0x49 0xc5 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (gpr s 13) (gpr s 0) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_2,f,Refine.cmpSpec_CF]

theorem x3f6a [DataModel σ] (h : CertCursor emitCode origin s 0x3f6a) :
    ∃ t, CertCursor emitCode origin t (if cond s 2 then 0x3e9b else 0x3f70) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 2 then 0x3e9b else 0x3f70)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100003f6a)
      (jcc_rel32_effect_step 0x100003f6a 2 0xffffff2b) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100003f6a)
      (jcc_rel32_effect_exact 0x100003f6a 2 0xffffff2b) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 2 then pcAt 0x3e9b else pcAt 0x3f70) = _; cases cond s 2 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x3f70 (h : CertCursor bindingCode origin s 0x3f70) :
    ∃ t, CertCursor bindingCode origin t 0x3f77 ∧
      gpr t = setReg (gpr s) 7 (0x1009e7770) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3f77
    (lea_r64_effect_step 0x100003f70 0x48 (by decide) 7 (.rip 0x9e37f9) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100003f70 0x48 (by decide) 7 (.rip 0x9e37f9) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem x3f77 [DataModel σ] (h : CertCursor bindingCode origin s 0x3f77) (rd : DataReadable s (gpr s 5 + (-112#64)) 8) :
    ∃ t, CertCursor bindingCode origin t 0x3f7b ∧
      gpr t = setReg (gpr s) 6 (memLoad s.external (gpr s 5 + (-112#64)) 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3f7b
    (mov_r64_m64_effect_step_data 0x100003f77 0x48 (by decide) 6 (.base 5 (.d8 0x90)) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x100003f77 0x48 (by decide) 6 (.base 5 (.d8 0x90)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem x3f7b [DataModel σ] (h : CertCursor bindingCode origin s 0x3f7b) (rd : DataReadable s (gpr s 5 + (-104#64)) 8) :
    ∃ t, CertCursor bindingCode origin t 0x3f7f ∧
      gpr t = setReg (gpr s) 2 (memLoad s.external (gpr s 5 + (-104#64)) 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3f7f
    (mov_r64_m64_effect_step_data 0x100003f7b 0x48 (by decide) 2 (.base 5 (.d8 0x98)) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x100003f7b 0x48 (by decide) 2 (.base 5 (.d8 0x98)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem x3f7f [DataModel σ] [StackModel σ] (h : Binary.Site bindingCode s 0x3f7f)
    (w : DataWritable s (pushAddr s) 8) : ∃ t, Pushed s t 0x1f (pcAt 0x3f84) ∧ CertStep s t :=
  Checked.direct h w 0x1f 0x3f84 0xffffc09b rfl rfl rfl rfl (by decide)

theorem x3f84 [DataModel σ] (h : CertCursor bindingCode origin s 0x3f84) (rd : DataReadable s (gpr s 5 + (-64#64)) 8) :
    ∃ t, CertCursor bindingCode origin t 0x3f88 ∧
      gpr t = setReg (gpr s) 0 (memLoad s.external (gpr s 5 + (-64#64)) 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3f88
    (mov_r64_m64_effect_step_data 0x100003f84 0x48 (by decide) 0 (.base 5 (.d8 0xc0)) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x100003f84 0x48 (by decide) 0 (.base 5 (.d8 0xc0)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem x3f88 [DataModel σ] (h : Binary.Site bindingCode s 0x3f88)
    (w : DataWritable s 0x100de7770 4) :
    ∃ t, PutBlock s t 0x3f8e 0x100de7770 (dword s 0) := by
  refine putBlock (n := 32) h 0x3f8e w (dword s 0)
    (mov_m32_r32_low_effect_step_data 0x100003f88 0 (.rip 0xde37e2) (by decide) (by decide) (by decide))
    (mov_m32_r32_low_effect_exact_data 0x100003f88 0 (.rip 0xde37e2) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM32R32LowEffect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM32R32LowEffect]) rfl)

theorem x3f8e [DataModel σ] (h : CertCursor bindingCode origin s 0x3f8e) (rd : DataReadable s (gpr s 5 + (-56#64)) 4) :
    ∃ t, CertCursor bindingCode origin t 0x3f91 ∧
      gpr t = setReg (gpr s) 0 ((memLoad s.external (gpr s 5 + (-56#64)) 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3f91
    (mov_r32_m32_low_effect_step_data 0x100003f8e 0 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))
    (mov_r32_m32_low_effect_exact_data 0x100003f8e 0 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem x3f91 [DataModel σ] (h : Binary.Site bindingCode s 0x3f91)
    (w : DataWritable s 0x100de7774 4) :
    ∃ t, PutBlock s t 0x3f97 0x100de7774 (dword s 0) := by
  refine putBlock (n := 32) h 0x3f97 w (dword s 0)
    (mov_m32_r32_low_effect_step_data 0x100003f91 0 (.rip 0xde37dd) (by decide) (by decide) (by decide))
    (mov_m32_r32_low_effect_exact_data 0x100003f91 0 (.rip 0xde37dd) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM32R32LowEffect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM32R32LowEffect]) rfl)

theorem x3f97 [DataModel σ] (h : Binary.Site bindingCode s 0x3f97)
    (w : DataWritable s 0x1008a7748 4) :
    ∃ t, PutBlock s t 0x3f9d 0x1008a7748 (dword s 3) := by
  refine putBlock (n := 32) h 0x3f9d w (dword s 3)
    (mov_m32_r32_low_effect_step_data 0x100003f97 3 (.rip 0x8a37ab) (by decide) (by decide) (by decide))
    (mov_m32_r32_low_effect_exact_data 0x100003f97 3 (.rip 0x8a37ab) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM32R32LowEffect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM32R32LowEffect]) rfl)

theorem x3f9d [DataModel σ] (h : CertCursor bindingCode origin s 0x3f9d) (rd : DataReadable s (gpr s 5 + (-476#64)) 4) :
    ∃ t, CertCursor bindingCode origin t 0x3fa4 ∧
      gpr t = setReg (gpr s) 15 ((memLoad s.external (gpr s 5 + (-476#64)) 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3fa4
    (mov_r32_m32_effect_step_data 0x100003f9d 0x44 (by decide) 7 (.base 5 (.d32 0xfffffe24)) (by decide) (by decide) (by decide))
    (mov_r32_m32_effect_exact_data 0x100003f9d 0x44 (by decide) 7 (.base 5 (.d32 0xfffffe24)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 15) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 15,.rip]; simp; exact ne) rfl

theorem x3fa4 [DataModel σ] [StackModel σ] (h : CertCursor bindingCode origin s 0x3fa4) :
    ∃ t, CertCursor bindingCode origin t 0x3fa9 ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h 0x3fa9
    (jmp_rel8_effect_step_data 0x100003fa4 0x3 (Nat.lt_of_lt_of_le (by decide) h.wide))
    (jmp_rel8_effect_exact_data 0x100003fa4 0x3 (Nat.lt_of_lt_of_le (by decide) h.wide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked
