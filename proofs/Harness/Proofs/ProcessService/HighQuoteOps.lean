import Harness.Proofs.ProcessService.HighHistoryFrame
import Harness.Proofs.HighResponseFrame
import Harness.Proofs.ServiceDecodeQuoteOps

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

namespace JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked.Quote
open Transport
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open _root_.JobChannel.Harness

variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u origin : X86.State σ}

theorem x40a3 (h : CertCursor quotedCode origin s 0x40a3) :
    ∃ t, CertCursor quotedCode origin t 0x40a6 ∧
      gpr t = setReg (gpr s) 5 (gpr s 4) := by
  obtain ⟨t,go,e⟩ := certExec h 0x40a6
    (mov_r64_r64_effect_step 0x1000040a3 0x48 0xe5 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x1000040a3 0x48 0xe5 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 5) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 5,.rip]; simp; exact ne) rfl

theorem x40af [DataModel σ] [StackModel σ] (h : Binary.Site quotedCode s 0x40af)
    (w : DataWritable s (pushAddr s) 8) : ∃ t, Pushed s t 0x40b0 (gpr s 0) ∧ CertStep s t := by
  obtain ⟨t,p⟩ := Decode.x40af h w
  exact ⟨t,p,certRecord h
    (push_r64_effect_step_data 0x1000040af 0x50 (by decide))
    (push_r64_effect_exact_data 0x1000040af 0x50 (by decide))
    ⟨h.rip,w⟩ rfl rfl p.step (by rw [p.rip]; decide)⟩

theorem x40b0 [DataModel σ] (h : CertCursor quotedCode origin s 0x40b0) (rd : DataReadable s (gpr s 7 + 0x8) 8) :
    ∃ t, CertCursor quotedCode origin t 0x40b4 ∧
      gpr t = setReg (gpr s) 0 (memLoad s.external (gpr s 7 + 0x8) 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x40b4
    (mov_r64_m64_effect_step_data 0x1000040b0 0x48 (by decide) 0 (.base 7 (.d8 0x8)) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x1000040b0 0x48 (by decide) 0 (.base 7 (.d8 0x8)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem x40b4 [DataModel σ] (h : CertCursor quotedCode origin s 0x40b4) (rd : DataReadable s (gpr s 7 + 0x10) 8) :
    ∃ t, CertCursor quotedCode origin t 0x40b8 ∧
      gpr t = setReg (gpr s) 1 (memLoad s.external (gpr s 7 + 0x10) 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x40b8
    (mov_r64_m64_effect_step_data 0x1000040b4 0x48 (by decide) 1 (.base 7 (.d8 0x10)) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x1000040b4 0x48 (by decide) 1 (.base 7 (.d8 0x10)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem x40b8 (h : CertCursor quotedCode origin s 0x40b8) :
    ∃ t, CertCursor quotedCode origin t 0x40bb ∧
      gpr t = setReg (gpr s) 12 ((dword s 12 ^^^ dword s 12).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x40bb
    (xor_r32_r32_rex_effect_step 0x1000040b8 0x45 0xe4 (by decide) (by decide))
    (xor_r32_r32_rex_effect_exact 0x1000040b8 0x45 0xe4 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 12) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 12,.flags,.rip]; simp; exact ne) rfl

theorem x40bb (h : CertCursor quotedCode origin s 0x40bb) :
    ∃ t, CertCursor quotedCode origin t 0x40be ∧
      gpr t = gpr s ∧
      cond t 4 = (gpr s 0 == gpr s 1) := by
  obtain ⟨t,go,e⟩ := certExec h 0x40be
    (cmp_r64_r64_effect_step 0x1000040bb 0x48 0xc8 (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x1000040bb 0x48 0xc8 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (gpr s 0) (gpr s 1) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF]

theorem x40be [DataModel σ] (h : CertCursor quotedCode origin s 0x40be) :
    ∃ t, CertCursor quotedCode origin t (if cond s 4 then 0x4374 else 0x40c4) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 4 then 0x4374 else 0x40c4)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000040be)
      (jcc_rel32_effect_step 0x1000040be 4 0x2b0) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000040be)
      (jcc_rel32_effect_exact 0x1000040be 4 0x2b0) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x4374 else pcAt 0x40c4) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x40c4 [DataModel σ] (h : CertCursor quotedCode origin s 0x40c4) (rd : DataReadable s (gpr s 0 + 0) 1) :
    ∃ t, CertCursor quotedCode origin t 0x40c7 ∧
      gpr t = gpr s ∧
      cond t 5 = !(memLoad s.external (gpr s 0 + 0) 8 == (0x22 : BitVec 8)) := by
  obtain ⟨t,go,e⟩ := certExec h 0x40c7
    (cmp_m8_imm8_effect_step_data 0x1000040c4 (.base 0 .none) (by decide) (by decide) (by decide) 0x22)
    (cmp_m8_imm8_effect_exact_data 0x1000040c4 (.base 0 .none) (by decide) (by decide) (by decide) 0x22)
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (memLoad s.external (gpr s 0 + 0) 8) ((0x22 : BitVec 8)) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

theorem x40c7 [DataModel σ] (h : CertCursor quotedCode origin s 0x40c7) :
    ∃ t, CertCursor quotedCode origin t (if cond s 5 then 0x4374 else 0x40cd) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 5 then 0x4374 else 0x40cd)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000040c7)
      (jcc_rel32_effect_step 0x1000040c7 5 0x2a7) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000040c7)
      (jcc_rel32_effect_exact 0x1000040c7 5 0x2a7) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0x4374 else pcAt 0x40cd) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x40cd (h : CertCursor quotedCode origin s 0x40cd) :
    ∃ t, CertCursor quotedCode origin t 0x40d0 ∧
      gpr t = setReg (gpr s) 3 (gpr s 7) := by
  obtain ⟨t,go,e⟩ := certExec h 0x40d0
    (mov_r64_r64_effect_step 0x1000040cd 0x48 0xfb (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x1000040cd 0x48 0xfb (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 3) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 3,.rip]; simp; exact ne) rfl

theorem x40d0 (h : CertCursor quotedCode origin s 0x40d0) :
    ∃ t, CertCursor quotedCode origin t 0x40d3 ∧
      gpr t = setReg (gpr s) 0 (gpr s 0 + 1) := by
  obtain ⟨t,go,e⟩ := certExec h 0x40d3
    (inc_r64_effect_step 0x1000040d0 0x48 0xc0 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x1000040d0 0x48 0xc0 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem x40d3 [DataModel σ] (h : Binary.Site quotedCode s 0x40d3)
    (w : DataWritable s (gpr s 7 + 0x8) 8) :
    ∃ t, Checked.PutBlock s t 0x40d7 (gpr s 7 + 0x8) (gpr s 0) := by
  refine Checked.putBlock (n := 64) h 0x40d7 w (gpr s 0)
    (mov_m64_r64_effect_step_data 0x1000040d3 0x48 (by decide) 0 (.base 7 (.d8 0x8)) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x1000040d3 0x48 (by decide) 0 (.base 7 (.d8 0x8)) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM64R64Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM64R64Effect]) rfl)

theorem x40d7 (h : CertCursor quotedCode origin s 0x40d7) :
    ∃ t, CertCursor quotedCode origin t 0x40da ∧
      gpr t = setReg (gpr s) 2 (gpr s 0) := by
  obtain ⟨t,go,e⟩ := certExec h 0x40da
    (mov_r64_r64_effect_step 0x1000040d7 0x48 0xc2 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x1000040d7 0x48 0xc2 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem x40da [DataModel σ] (h : CertCursor quotedCode origin s 0x40da) (rd : DataReadable s (gpr s 7 + 0) 8) :
    ∃ t, CertCursor quotedCode origin t 0x40dd ∧
      gpr t = setReg (gpr s) 2 (gpr s 2 - memLoad s.external (gpr s 7 + 0) 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x40dd
    (sub_r64_m64_effect_step_data 0x1000040da 0x48 (by decide) 2 (.base 7 .none) (by decide) (by decide) (by decide))
    (sub_r64_m64_effect_exact_data 0x1000040da 0x48 (by decide) 2 (.base 7 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.flags,.rip]; simp; exact ne) rfl

theorem x40dd [DataModel σ] (h : Binary.Site quotedCode s 0x40dd)
    (w : DataWritable s (gpr s 6 + 0) 4) :
    ∃ t, Checked.PutBlock s t 0x40df (gpr s 6 + 0) (dword s 2) := by
  refine Checked.putBlock (n := 32) h 0x40df w (dword s 2)
    (mov_m32_r32_low_effect_step_data 0x1000040dd 2 (.base 6 .none) (by decide) (by decide) (by decide))
    (mov_m32_r32_low_effect_exact_data 0x1000040dd 2 (.base 6 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM32R32LowEffect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM32R32LowEffect]) rfl)

theorem x40df (h : CertCursor quotedCode origin s 0x40df) :
    ∃ t, CertCursor quotedCode origin t 0x40e2 ∧
      gpr t = gpr s ∧
      cond t 3 = !decide ((gpr s 0).toNat < (gpr s 1).toNat) := by
  obtain ⟨t,go,e⟩ := certExec h 0x40e2
    (cmp_r64_r64_effect_step 0x1000040df 0x48 0xc8 (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x1000040df 0x48 0xc8 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (gpr s 0) (gpr s 1) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_3,f,Refine.cmpSpec_CF]

theorem x40e2 [DataModel σ] (h : CertCursor quotedCode origin s 0x40e2) :
    ∃ t, CertCursor quotedCode origin t (if cond s 3 then 0x4374 else 0x40e8) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 3 then 0x4374 else 0x40e8)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000040e2)
      (jcc_rel32_effect_step 0x1000040e2 3 0x28c) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000040e2)
      (jcc_rel32_effect_exact 0x1000040e2 3 0x28c) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 3 then pcAt 0x4374 else pcAt 0x40e8) = _; cases cond s 3 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x40e8 (h : CertCursor quotedCode origin s 0x40e8) :
    ∃ t, CertCursor quotedCode origin t 0x40ea ∧
      gpr t = setReg (gpr s) 2 ((dword s 2).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x40ea
    (mov_r32_r32_effect_step 0x1000040e8 0xd2 (by decide))
    (mov_r32_r32_effect_exact 0x1000040e8 0xd2 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem x40ea (h : CertCursor quotedCode origin s 0x40ea) :
    ∃ t, CertCursor quotedCode origin t 0x40f1 ∧
      gpr t = setReg (gpr s) 13 (0x1009e7770) := by
  obtain ⟨t,go,e⟩ := certExec h 0x40f1
    (lea_r64_effect_step 0x1000040ea 0x4c (by decide) 5 (.rip 0x9e367f) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x1000040ea 0x4c (by decide) 5 (.rip 0x9e367f) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 13) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 13,.rip]; simp; exact ne) rfl

theorem x40f1 (h : CertCursor quotedCode origin s 0x40f1) :
    ∃ t, CertCursor quotedCode origin t 0x40f4 ∧
      gpr t = setReg (gpr s) 13 (gpr s 13 + gpr s 2) := by
  obtain ⟨t,go,e⟩ := certExec h 0x40f4
    (add_r64_r64_effect_step 0x1000040f1 0x49 0xd5 (by decide) (by decide))
    (add_r64_r64_effect_exact 0x1000040f1 0x49 0xd5 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 13) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 13,.flags,.rip]; simp; exact ne) rfl

theorem x40f4 (h : CertCursor quotedCode origin s 0x40f4) :
    ∃ t, CertCursor quotedCode origin t 0x40fe ∧
      gpr t = setReg (gpr s) 7 (0x400000000002001) := by
  obtain ⟨t,go,e⟩ := certExec h 0x40fe
    (mov_r64_imm64_effect_step 0x1000040f4 0x48 0xbf (by decide) (by decide) 0x400000000002001)
    (mov_r64_imm64_effect_exact 0x1000040f4 0x48 0xbf (by decide) (by decide) 0x400000000002001)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem x40fe (h : CertCursor quotedCode origin s 0x40fe) :
    ∃ t, CertCursor quotedCode origin t 0x4102 ∧
      gpr t = setReg (gpr s) 6 ((gpr s 5 + (-44#64))) := by
  obtain ⟨t,go,e⟩ := certExec h 0x4102
    (lea_r64_effect_step 0x1000040fe 0x48 (by decide) 6 (.base 5 (.d8 0xd4)) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x1000040fe 0x48 (by decide) 6 (.base 5 (.d8 0xd4)) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem x4102 (h : CertCursor quotedCode origin s 0x4102) :
    ∃ t, CertCursor quotedCode origin t 0x4105 ∧
      gpr t = setReg (gpr s) 12 ((dword s 12 ^^^ dword s 12).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x4105
    (xor_r32_r32_rex_effect_step 0x100004102 0x45 0xe4 (by decide) (by decide))
    (xor_r32_r32_rex_effect_exact 0x100004102 0x45 0xe4 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 12) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 12,.flags,.rip]; simp; exact ne) rfl

theorem x4105 (h : CertCursor quotedCode origin s 0x4105) :
    ∃ t, CertCursor quotedCode origin t 0x4109 ∧
      gpr t = setReg (gpr s) 2 ((gpr s 0 + 0x1)) := by
  obtain ⟨t,go,e⟩ := certExec h 0x4109
    (lea_r64_effect_step 0x100004105 0x48 (by decide) 2 (.base 0 (.d8 0x1)) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100004105 0x48 (by decide) 2 (.base 0 (.d8 0x1)) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem x4109 [DataModel σ] (h : Binary.Site quotedCode s 0x4109)
    (w : DataWritable s (gpr s 3 + 0x8) 8) :
    ∃ t, Checked.PutBlock s t 0x410d (gpr s 3 + 0x8) (gpr s 2) := by
  refine Checked.putBlock (n := 64) h 0x410d w (gpr s 2)
    (mov_m64_r64_effect_step_data 0x100004109 0x48 (by decide) 2 (.base 3 (.d8 0x8)) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x100004109 0x48 (by decide) 2 (.base 3 (.d8 0x8)) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM64R64Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM64R64Effect]) rfl)

theorem x410d [DataModel σ] (h : CertCursor quotedCode origin s 0x410d) (rd : DataReadable s (gpr s 0 + 0) 1) :
    ∃ t, CertCursor quotedCode origin t 0x4111 ∧
      gpr t = setReg (gpr s) 14 (((memLoad s.external (gpr s 0 + 0) 8).setWidth 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x4111
    (movzx_r32_m8_rex_effect_step_data 0x10000410d 0x44 (by decide) 6 (.base 0 .none) (by decide) (by decide) (by decide))
    (movzx_r32_m8_rex_effect_exact_data 0x10000410d 0x44 (by decide) 6 (.base 0 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 14) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 14,.rip]; simp; exact ne) rfl

theorem x4111 (h : CertCursor quotedCode origin s 0x4111) :
    ∃ t, CertCursor quotedCode origin t 0x4115 ∧
      gpr t = gpr s ∧
      cond t 4 = (dword s 14 == (0x22 : BitVec 32)) := by
  obtain ⟨t,go,e⟩ := certExec h 0x4115
    (cmp_r32_imm8_rex_effect_step 0x100004111 0x41 0xfe 0x22 (by decide) (by decide) (by decide))
    (cmp_r32_imm8_rex_effect_exact 0x100004111 0x41 0xfe 0x22 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 14) ((0x22 : BitVec 32)) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF]

theorem x4115 [DataModel σ] (h : CertCursor quotedCode origin s 0x4115) :
    ∃ t, CertCursor quotedCode origin t (if cond s 4 then 0x4369 else 0x411b) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 4 then 0x4369 else 0x411b)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100004115)
      (jcc_rel32_effect_step 0x100004115 4 0x24e) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100004115)
      (jcc_rel32_effect_exact 0x100004115 4 0x24e) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x4369 else pcAt 0x411b) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x411b (h : CertCursor quotedCode origin s 0x411b) :
    ∃ t, CertCursor quotedCode origin t 0x411f ∧
      gpr t = gpr s ∧
      cond t 2 = decide ((octet s 14).toNat < ((0x20 : BitVec 8)).toNat) := by
  obtain ⟨t,go,e⟩ := certExec h 0x411f
    (cmp_r8_imm8_rex_effect_step 0x10000411b 0x41 0xfe 0x20 (by decide) (by decide) (by decide))
    (cmp_r8_imm8_rex_effect_exact 0x10000411b 0x41 0xfe 0x20 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (octet s 14) ((0x20 : BitVec 8)) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_2,f,Refine.cmpSpec_CF]

theorem x411f [DataModel σ] (h : CertCursor quotedCode origin s 0x411f) :
    ∃ t, CertCursor quotedCode origin t (if cond s 2 then 0x4374 else 0x4125) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 2 then 0x4374 else 0x4125)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000411f)
      (jcc_rel32_effect_step 0x10000411f 2 0x24f) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000411f)
      (jcc_rel32_effect_exact 0x10000411f 2 0x24f) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 2 then pcAt 0x4374 else pcAt 0x4125) = _; cases cond s 2 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x4125 (h : CertCursor quotedCode origin s 0x4125) :
    ∃ t, CertCursor quotedCode origin t 0x4129 ∧
      gpr t = gpr s ∧
      cond t 5 = !(dword s 14 == (0x5c : BitVec 32)) := by
  obtain ⟨t,go,e⟩ := certExec h 0x4129
    (cmp_r32_imm8_rex_effect_step 0x100004125 0x41 0xfe 0x5c (by decide) (by decide) (by decide))
    (cmp_r32_imm8_rex_effect_exact 0x100004125 0x41 0xfe 0x5c (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 14) ((0x5c : BitVec 32)) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

theorem x4129 [DataModel σ] (h : CertCursor quotedCode origin s 0x4129) :
    ∃ t, CertCursor quotedCode origin t (if cond s 5 then 0x434c else 0x412f) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 5 then 0x434c else 0x412f)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100004129)
      (jcc_rel32_effect_step 0x100004129 5 0x21d) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100004129)
      (jcc_rel32_effect_exact 0x100004129 5 0x21d) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0x434c else pcAt 0x412f) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x412f (h : CertCursor quotedCode origin s 0x412f) :
    ∃ t, CertCursor quotedCode origin t 0x4132 ∧
      gpr t = gpr s ∧
      cond t 4 = (gpr s 2 == gpr s 1) := by
  obtain ⟨t,go,e⟩ := certExec h 0x4132
    (cmp_r64_r64_effect_step 0x10000412f 0x48 0xca (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x10000412f 0x48 0xca (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (gpr s 2) (gpr s 1) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF]

theorem x4132 [DataModel σ] (h : CertCursor quotedCode origin s 0x4132) :
    ∃ t, CertCursor quotedCode origin t (if cond s 4 then 0x4374 else 0x4138) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 4 then 0x4374 else 0x4138)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100004132)
      (jcc_rel32_effect_step 0x100004132 4 0x23c) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100004132)
      (jcc_rel32_effect_exact 0x100004132 4 0x23c) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x4374 else pcAt 0x4138) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x4138 (h : CertCursor quotedCode origin s 0x4138) :
    ∃ t, CertCursor quotedCode origin t 0x413c ∧
      gpr t = setReg (gpr s) 1 ((gpr s 0 + 0x2)) := by
  obtain ⟨t,go,e⟩ := certExec h 0x413c
    (lea_r64_effect_step 0x100004138 0x48 (by decide) 1 (.base 0 (.d8 0x2)) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100004138 0x48 (by decide) 1 (.base 0 (.d8 0x2)) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem x413c [DataModel σ] (h : Binary.Site quotedCode s 0x413c)
    (w : DataWritable s (gpr s 3 + 0x8) 8) :
    ∃ t, Checked.PutBlock s t 0x4140 (gpr s 3 + 0x8) (gpr s 1) := by
  refine Checked.putBlock (n := 64) h 0x4140 w (gpr s 1)
    (mov_m64_r64_effect_step_data 0x10000413c 0x48 (by decide) 1 (.base 3 (.d8 0x8)) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x10000413c 0x48 (by decide) 1 (.base 3 (.d8 0x8)) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM64R64Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM64R64Effect]) rfl)

theorem x4140 [DataModel σ] (h : CertCursor quotedCode origin s 0x4140) (rd : DataReadable s (gpr s 0 + 0x1) 1) :
    ∃ t, CertCursor quotedCode origin t 0x4145 ∧
      gpr t = setReg (gpr s) 14 (((memLoad s.external (gpr s 0 + 0x1) 8).setWidth 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x4145
    (movzx_r32_m8_rex_effect_step_data 0x100004140 0x44 (by decide) 6 (.base 0 (.d8 0x1)) (by decide) (by decide) (by decide))
    (movzx_r32_m8_rex_effect_exact_data 0x100004140 0x44 (by decide) 6 (.base 0 (.d8 0x1)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 14) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 14,.rip]; simp; exact ne) rfl

theorem x4145 [DataModel σ] (h : Binary.Site quotedCode s 0x4145)
    (w : DataWritable s (gpr s 5 + (-44#64)) 4) :
    ∃ t, Checked.PutBlock s t 0x4149 (gpr s 5 + (-44#64)) (dword s 14) := by
  refine Checked.putBlock (n := 32) h 0x4149 w (dword s 14)
    (mov_m32_r32_effect_step_data 0x100004145 0x44 (by decide) 6 (.base 5 (.d8 0xd4)) (by decide) (by decide) (by decide))
    (mov_m32_r32_effect_exact_data 0x100004145 0x44 (by decide) 6 (.base 5 (.d8 0xd4)) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM32R32Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM32R32Effect]) rfl)

theorem x4149 (h : CertCursor quotedCode origin s 0x4149) :
    ∃ t, CertCursor quotedCode origin t 0x414d ∧
      gpr t = gpr s ∧
      cond t 14 = condHolds 14 (cmpSpec (dword s 14) ((0x65 : BitVec 32))) := by
  obtain ⟨t,go,e⟩ := certExec h 0x414d
    (cmp_r32_imm8_rex_effect_step 0x100004149 0x41 0xfe 0x65 (by decide) (by decide) (by decide))
    (cmp_r32_imm8_rex_effect_exact 0x100004149 0x41 0xfe 0x65 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 14) ((0x65 : BitVec 32)) := sameFlags e.flags
    rw [CoreTransfer.cond,f]

theorem x414d [DataModel σ] (h : CertCursor quotedCode origin s 0x414d) :
    ∃ t, CertCursor quotedCode origin t (if cond s 14 then 0x41dd else 0x4153) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 14 then 0x41dd else 0x4153)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000414d)
      (jcc_rel32_effect_step 0x10000414d 14 0x8a) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000414d)
      (jcc_rel32_effect_exact 0x10000414d 14 0x8a) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 14 then pcAt 0x41dd else pcAt 0x4153) = _; cases cond s 14 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x4153 (h : CertCursor quotedCode origin s 0x4153) :
    ∃ t, CertCursor quotedCode origin t 0x4157 ∧
      gpr t = gpr s ∧
      cond t 14 = condHolds 14 (cmpSpec (dword s 14) ((0x71 : BitVec 32))) := by
  obtain ⟨t,go,e⟩ := certExec h 0x4157
    (cmp_r32_imm8_rex_effect_step 0x100004153 0x41 0xfe 0x71 (by decide) (by decide) (by decide))
    (cmp_r32_imm8_rex_effect_exact 0x100004153 0x41 0xfe 0x71 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 14) ((0x71 : BitVec 32)) := sameFlags e.flags
    rw [CoreTransfer.cond,f]

theorem x4157 [DataModel σ] (h : CertCursor quotedCode origin s 0x4157) :
    ∃ t, CertCursor quotedCode origin t (if cond s 14 then 0x4205 else 0x415d) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 14 then 0x4205 else 0x415d)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100004157)
      (jcc_rel32_effect_step 0x100004157 14 0xa8) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100004157)
      (jcc_rel32_effect_exact 0x100004157 14 0xa8) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 14 then pcAt 0x4205 else pcAt 0x415d) = _; cases cond s 14 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x415d (h : CertCursor quotedCode origin s 0x415d) :
    ∃ t, CertCursor quotedCode origin t 0x4161 ∧
      gpr t = gpr s ∧
      cond t 4 = (dword s 14 == (0x72 : BitVec 32)) := by
  obtain ⟨t,go,e⟩ := certExec h 0x4161
    (cmp_r32_imm8_rex_effect_step 0x10000415d 0x41 0xfe 0x72 (by decide) (by decide) (by decide))
    (cmp_r32_imm8_rex_effect_exact 0x10000415d 0x41 0xfe 0x72 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 14) ((0x72 : BitVec 32)) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF]

theorem x4161 [DataModel σ] (h : CertCursor quotedCode origin s 0x4161) :
    ∃ t, CertCursor quotedCode origin t (if cond s 4 then 0x422b else 0x4167) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 4 then 0x422b else 0x4167)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100004161)
      (jcc_rel32_effect_step 0x100004161 4 0xc4) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100004161)
      (jcc_rel32_effect_exact 0x100004161 4 0xc4) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x422b else pcAt 0x4167) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x4167 (h : CertCursor quotedCode origin s 0x4167) :
    ∃ t, CertCursor quotedCode origin t 0x416b ∧
      gpr t = gpr s ∧
      cond t 4 = (dword s 14 == (0x74 : BitVec 32)) := by
  obtain ⟨t,go,e⟩ := certExec h 0x416b
    (cmp_r32_imm8_rex_effect_step 0x100004167 0x41 0xfe 0x74 (by decide) (by decide) (by decide))
    (cmp_r32_imm8_rex_effect_exact 0x100004167 0x41 0xfe 0x74 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 14) ((0x74 : BitVec 32)) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF]

theorem x416b [DataModel σ] (h : CertCursor quotedCode origin s 0x416b) :
    ∃ t, CertCursor quotedCode origin t (if cond s 4 then 0x4220 else 0x4171) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 4 then 0x4220 else 0x4171)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000416b)
      (jcc_rel32_effect_step 0x10000416b 4 0xaf) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000416b)
      (jcc_rel32_effect_exact 0x10000416b 4 0xaf) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x4220 else pcAt 0x4171) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x4171 (h : CertCursor quotedCode origin s 0x4171) :
    ∃ t, CertCursor quotedCode origin t 0x4175 ∧
      gpr t = gpr s ∧
      cond t 5 = !(dword s 14 == (0x75 : BitVec 32)) := by
  obtain ⟨t,go,e⟩ := certExec h 0x4175
    (cmp_r32_imm8_rex_effect_step 0x100004171 0x41 0xfe 0x75 (by decide) (by decide) (by decide))
    (cmp_r32_imm8_rex_effect_exact 0x100004171 0x41 0xfe 0x75 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 14) ((0x75 : BitVec 32)) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

theorem x4175 [DataModel σ] (h : CertCursor quotedCode origin s 0x4175) :
    ∃ t, CertCursor quotedCode origin t (if cond s 5 then 0x4374 else 0x417b) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 5 then 0x4374 else 0x417b)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100004175)
      (jcc_rel32_effect_step 0x100004175 5 0x1f9) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100004175)
      (jcc_rel32_effect_exact 0x100004175 5 0x1f9) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0x4374 else pcAt 0x417b) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x417b (h : CertCursor quotedCode origin s 0x417b) :
    ∃ t, CertCursor quotedCode origin t 0x417e ∧
      gpr t = setReg (gpr s) 7 (gpr s 3) := by
  obtain ⟨t,go,e⟩ := certExec h 0x417e
    (mov_r64_r64_effect_step 0x10000417b 0x48 0xdf (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x10000417b 0x48 0xdf (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem x417e (h : CertCursor quotedCode origin s 0x417e) :
    ∃ t, CertCursor quotedCode origin t 0x4181 ∧
      gpr t = setReg (gpr s) 15 (gpr s 6) := by
  obtain ⟨t,go,e⟩ := certExec h 0x4181
    (mov_r64_r64_effect_step 0x10000417e 0x49 0xf7 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x10000417e 0x49 0xf7 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 15) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 15,.rip]; simp; exact ne) rfl

theorem x4181 [DataModel σ] [StackModel σ] (h : Binary.Site quotedCode s 0x4181)
    (w : DataWritable s (pushAddr s) 8) : ∃ t, Pushed s t 0x4386 (pcAt 0x4186) ∧ CertStep s t :=
  Checked.direct h w 0x4386 0x4186 0x200 rfl rfl rfl rfl (by decide)

open ToolsArgs (ReturnLayout SavedLayout slotSP)
variable {after : σ} {verdict : Word} [DataModel σ]

theorem quotedSave [StackModel σ] (layout : SavedLayout quotedCode s) (start : Binary.Site quotedCode s 0x40a2) :
    ∃ t, Saving quotedCode s t 0x40af 6 ∧ gpr t 5 = slotSP s 1 := by
  have p : Saving quotedCode s s 0x40a2 0 := Saving.start start
  obtain ⟨a,pa,_⟩ := Saving.pushSlot layout p (by decide) rfl 0x40a3 1
    (push_r64_effect_step_data 0x1000040a2 0x55 (by decide))
    (push_r64_effect_exact_data 0x1000040a2 0x55 (by decide)) rfl rfl rfl
  obtain ⟨b,pb,gb⟩ := x40a3 (CertCursor.start pa.toSite)
  have p1 := pa.setBP pb gb
  obtain ⟨t2,p2,bp2⟩ := Saving.pushSlot layout p1 (by decide)
    (p1.keep _ (by decide) (by decide)) 0x40a8 2
    (push_r64_rex_effect_step_data 0x1000040a6 0x41 0x57 (by decide) (by decide))
    (push_r64_rex_effect_exact_data 0x1000040a6 0x41 0x57 (by decide) (by decide)) rfl rfl rfl
  obtain ⟨t3,p3,bp3⟩ := Saving.pushSlot layout p2 (by decide)
    (p2.keep _ (by decide) (by decide)) 0x40aa 2
    (push_r64_rex_effect_step_data 0x1000040a8 0x41 0x56 (by decide) (by decide))
    (push_r64_rex_effect_exact_data 0x1000040a8 0x41 0x56 (by decide) (by decide)) rfl rfl rfl
  obtain ⟨t4,p4,bp4⟩ := Saving.pushSlot layout p3 (by decide)
    (p3.keep _ (by decide) (by decide)) 0x40ac 2
    (push_r64_rex_effect_step_data 0x1000040aa 0x41 0x55 (by decide) (by decide))
    (push_r64_rex_effect_exact_data 0x1000040aa 0x41 0x55 (by decide) (by decide)) rfl rfl rfl
  obtain ⟨t5,p5,bp5⟩ := Saving.pushSlot layout p4 (by decide)
    (p4.keep _ (by decide) (by decide)) 0x40ae 2
    (push_r64_rex_effect_step_data 0x1000040ac 0x41 0x54 (by decide) (by decide))
    (push_r64_rex_effect_exact_data 0x1000040ac 0x41 0x54 (by decide) (by decide)) rfl rfl rfl
  obtain ⟨t6,p6,bp6⟩ := Saving.pushSlot layout p5 (by decide)
    (p5.keep _ (by decide) (by decide)) 0x40af 1
    (push_r64_effect_step_data 0x1000040ae 0x53 (by decide))
    (push_r64_effect_exact_data 0x1000040ae 0x53 (by decide)) rfl rfl rfl
  refine ⟨t6,p6,?_⟩
  rw [bp6,bp5,bp4,bp3,bp2,gb]; exact pa.sp

theorem quotedRestore [StackModel σ] (layout : ReturnLayout s after)
    (p6 : Exiting quotedCode s t 0x437b 6 after verdict) (safe : SafeReturn (stackTop s)) :
    ∃ u, Back s u after verdict ∧ CertWalk s u := by
  obtain ⟨t5,p5⟩ := Exiting.popSlot layout p6 (by decide) 0x437c 1
    (pop_r64_effect_step_data 0x10000437b 0x5b (by decide) (by decide))
    (pop_r64_effect_exact_data 0x10000437b 0x5b (by decide)) rfl rfl rfl
  obtain ⟨t4,p4⟩ := Exiting.popSlot layout p5 (by decide) 0x437e 2
    (pop_r64_rex_effect_step_data 0x10000437c 0x41 0x5c (by decide) (by decide) (by decide))
    (pop_r64_rex_effect_exact_data 0x10000437c 0x41 0x5c (by decide) (by decide)) rfl rfl rfl
  obtain ⟨t3,p3⟩ := Exiting.popSlot layout p4 (by decide) 0x4380 2
    (pop_r64_rex_effect_step_data 0x10000437e 0x41 0x5d (by decide) (by decide) (by decide))
    (pop_r64_rex_effect_exact_data 0x10000437e 0x41 0x5d (by decide) (by decide)) rfl rfl rfl
  obtain ⟨t2,p2⟩ := Exiting.popSlot layout p3 (by decide) 0x4382 2
    (pop_r64_rex_effect_step_data 0x100004380 0x41 0x5e (by decide) (by decide) (by decide))
    (pop_r64_rex_effect_exact_data 0x100004380 0x41 0x5e (by decide) (by decide)) rfl rfl rfl
  obtain ⟨t1,p1⟩ := Exiting.popSlot layout p2 (by decide) 0x4384 2
    (pop_r64_rex_effect_step_data 0x100004382 0x41 0x5f (by decide) (by decide) (by decide))
    (pop_r64_rex_effect_exact_data 0x100004382 0x41 0x5f (by decide) (by decide)) rfl rfl rfl
  obtain ⟨t0,p0⟩ := Exiting.popSlot layout p1 (by decide) 0x4385 1
    (pop_r64_effect_step_data 0x100004384 0x5d (by decide) (by decide))
    (pop_r64_effect_exact_data 0x100004384 0x5d (by decide)) rfl rfl rfl
  exact Exiting.leave layout p0 rfl rfl safe

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked.Quote
