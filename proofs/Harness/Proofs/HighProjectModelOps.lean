import Harness.Proofs.HighResponseFrame
import Harness.Proofs.ProcessService.HighHistoryFrame

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

namespace JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked.Project
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open _root_.JobChannel.Harness
open Transport (CertCursor CertStep certExec)

variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u origin : X86.State σ}

theorem x386c [DataModel σ] (h : CertCursor rootCode origin s 0x386c) (rd : DataReadable s (gpr s 5 + (-460#64)) 4) :
    ∃ t, CertCursor rootCode origin t 0x3872 ∧
      gpr t = setReg (gpr s) 7 ((memLoad s.external (gpr s 5 + (-460#64)) 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3872
    (mov_r32_m32_low_effect_step_data 0x10000386c 7 (.base 5 (.d32 0xfffffe34)) (by decide) (by decide) (by decide))
    (mov_r32_m32_low_effect_exact_data 0x10000386c 7 (.base 5 (.d32 0xfffffe34)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem x3872 [DataModel σ] [StackModel σ] (h : Binary.Site rootCode s 0x3872)
    (w : DataWritable s (pushAddr s) 8) : ∃ t, Pushed s t 0x45e6 (pcAt 0x3877) ∧ CertStep s t :=
  Checked.direct h w 0x45e6 0x3877 0xd6f rfl rfl rfl rfl (by decide)

theorem x3877 (h : CertCursor rootCode origin s 0x3877) :
    ∃ t, CertCursor rootCode origin t 0x3879 ∧
      gpr t = gpr s ∧
      cond t 4 = (dword s 0 == 0) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3879
    (test_r32_r32_effect_step 0x100003877 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x100003877 0xc0 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((dword s 0 &&& dword s 0) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,f,BitVec.and_self]

theorem x3879 [DataModel σ] (h : CertCursor rootCode origin s 0x3879) :
    ∃ t, CertCursor rootCode origin t (if cond s 4 then 0x3fa6 else 0x387f) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 4 then 0x3fa6 else 0x387f)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100003879)
      (jcc_rel32_effect_step 0x100003879 4 0x727) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100003879)
      (jcc_rel32_effect_exact 0x100003879 4 0x727) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x3fa6 else pcAt 0x387f) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x387f (h : CertCursor rootCode origin s 0x387f) :
    ∃ t, CertCursor rootCode origin t 0x3882 ∧
      gpr t = setReg (gpr s) 1 (gpr s 12) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3882
    (mov_r64_r64_effect_step 0x10000387f 0x4c 0xe1 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x10000387f 0x4c 0xe1 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem x3882 [DataModel σ] (h : CertCursor rootCode origin s 0x3882) (rd : DataReadable s (gpr s 5 + (-456#64)) 4) :
    ∃ t, CertCursor rootCode origin t 0x3888 ∧
      gpr t = setReg (gpr s) 0 ((memLoad s.external (gpr s 5 + (-456#64)) 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3888
    (mov_r32_m32_low_effect_step_data 0x100003882 0 (.base 5 (.d32 0xfffffe38)) (by decide) (by decide) (by decide))
    (mov_r32_m32_low_effect_exact_data 0x100003882 0 (.base 5 (.d32 0xfffffe38)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem x3888 (h : CertCursor rootCode origin s 0x3888) :
    ∃ t, CertCursor rootCode origin t 0x388b ∧
      gpr t = gpr s ∧
      cond t 4 = (gpr s 0 == 0) := by
  obtain ⟨t,go,e⟩ := certExec h 0x388b
    (test_r64_r64_effect_step 0x100003888 0x48 0xc0 (by decide) (by decide))
    (test_r64_r64_effect_exact 0x100003888 0x48 0xc0 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((gpr s 0 &&& gpr s 0) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,f,BitVec.and_self]

theorem x388b [DataModel σ] (h : CertCursor rootCode origin s 0x388b) :
    ∃ t, CertCursor rootCode origin t (if cond s 4 then 0x3904 else 0x388d) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 4 then 0x3904 else 0x388d)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000388b)
      (jcc_rel8_effect_step 0x10000388b 4 0x77) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000388b)
      (jcc_rel8_effect_exact 0x10000388b 4 0x77) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x3904 else pcAt 0x388d) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x388d (h : CertCursor rootCode origin s 0x388d) :
    ∃ t, CertCursor rootCode origin t 0x3891 ∧
      gpr t = setReg (gpr s) 0 ((gpr s 0 + (gpr s 0 <<< (2 : Nat)) + 0)) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3891
    (lea_r64_effect_step 0x10000388d 0x48 (by decide) 0 (.sib 0 (some 0) 2 .none) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x10000388d 0x48 (by decide) 0 (.sib 0 (some 0) 2 .none) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem x3891 [DataModel σ] (h : CertCursor rootCode origin s 0x3891) (rd : DataReadable s (gpr s 1 + (gpr s 0 <<< (2 : Nat)) + 0) 4) :
    ∃ t, CertCursor rootCode origin t 0x3895 ∧
      gpr t = gpr s ∧
      cond t 5 = !(memLoad s.external (gpr s 1 + (gpr s 0 <<< (2 : Nat)) + 0) 32 == (0x3 : BitVec 32)) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3895
    (cmp_m32_imm8_effect_step_data 0x100003891 (.sib 1 (some 0) 2 .none) (by decide) (by decide) (by decide) 0x3)
    (cmp_m32_imm8_effect_exact_data 0x100003891 (.sib 1 (some 0) 2 .none) (by decide) (by decide) (by decide) 0x3)
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (memLoad s.external (gpr s 1 + (gpr s 0 <<< (2 : Nat)) + 0) 32) ((0x3 : BitVec 32)) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

theorem x3895 [DataModel σ] (h : CertCursor rootCode origin s 0x3895) :
    ∃ t, CertCursor rootCode origin t (if cond s 5 then 0x3fa6 else 0x389b) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 5 then 0x3fa6 else 0x389b)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100003895)
      (jcc_rel32_effect_step 0x100003895 5 0x70b) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100003895)
      (jcc_rel32_effect_exact 0x100003895 5 0x70b) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0x3fa6 else pcAt 0x389b) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x389b [DataModel σ] (h : CertCursor rootCode origin s 0x389b) (rd : DataReadable s (gpr s 1 + (gpr s 0 <<< (2 : Nat)) + 0xc) 4) :
    ∃ t, CertCursor rootCode origin t 0x389f ∧
      gpr t = setReg (gpr s) 7 ((memLoad s.external (gpr s 1 + (gpr s 0 <<< (2 : Nat)) + 0xc) 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x389f
    (mov_r32_m32_low_effect_step_data 0x10000389b 7 (.sib 1 (some 0) 2 (.d8 0xc)) (by decide) (by decide) (by decide))
    (mov_r32_m32_low_effect_exact_data 0x10000389b 7 (.sib 1 (some 0) 2 (.d8 0xc)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem x389f (h : CertCursor rootCode origin s 0x389f) :
    ∃ t, CertCursor rootCode origin t 0x38a6 ∧
      gpr t = setReg (gpr s) 0 (0x1009e7770) := by
  obtain ⟨t,go,e⟩ := certExec h 0x38a6
    (lea_r64_effect_step 0x10000389f 0x48 (by decide) 0 (.rip 0x9e3eca) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x10000389f 0x48 (by decide) 0 (.rip 0x9e3eca) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem x38a6 [DataModel σ] (h : CertCursor rootCode origin s 0x38a6) (rd : DataReadable s (gpr s 7 + (gpr s 0 <<< (0 : Nat)) + 0) 1) :
    ∃ t, CertCursor rootCode origin t 0x38aa ∧
      gpr t = gpr s ∧
      cond t 4 = (memLoad s.external (gpr s 7 + (gpr s 0 <<< (0 : Nat)) + 0) 8 == (0x0 : BitVec 8)) := by
  obtain ⟨t,go,e⟩ := certExec h 0x38aa
    (cmp_m8_imm8_effect_step_data 0x1000038a6 (.sib 7 (some 0) 0 .none) (by decide) (by decide) (by decide) 0x0)
    (cmp_m8_imm8_effect_exact_data 0x1000038a6 (.sib 7 (some 0) 0 .none) (by decide) (by decide) (by decide) 0x0)
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (memLoad s.external (gpr s 7 + (gpr s 0 <<< (0 : Nat)) + 0) 8) ((0x0 : BitVec 8)) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF]

theorem x38aa [DataModel σ] (h : CertCursor rootCode origin s 0x38aa) :
    ∃ t, CertCursor rootCode origin t (if cond s 4 then 0x3fa6 else 0x38b0) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 4 then 0x3fa6 else 0x38b0)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000038aa)
      (jcc_rel32_effect_step 0x1000038aa 4 0x6f6) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000038aa)
      (jcc_rel32_effect_exact 0x1000038aa 4 0x6f6) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x3fa6 else pcAt 0x38b0) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x38b0 (h : CertCursor rootCode origin s 0x38b0) :
    ∃ t, CertCursor rootCode origin t 0x38b7 ∧
      gpr t = setReg (gpr s) 0 (0x1009e7770) := by
  obtain ⟨t,go,e⟩ := certExec h 0x38b7
    (lea_r64_effect_step 0x1000038b0 0x48 (by decide) 0 (.rip 0x9e3eb9) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x1000038b0 0x48 (by decide) 0 (.rip 0x9e3eb9) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem x38b7 (h : CertCursor rootCode origin s 0x38b7) :
    ∃ t, CertCursor rootCode origin t 0x38ba ∧
      gpr t = setReg (gpr s) 7 (gpr s 7 + gpr s 0) := by
  obtain ⟨t,go,e⟩ := certExec h 0x38ba
    (add_r64_r64_effect_step 0x1000038b7 0x48 0xc7 (by decide) (by decide))
    (add_r64_r64_effect_exact 0x1000038b7 0x48 0xc7 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.flags,.rip]; simp; exact ne) rfl

theorem x38ba [DataModel σ] [StackModel σ] (h : Binary.Site rootCode s 0x38ba)
    (w : DataWritable s (pushAddr s) 8) : ∃ t, Pushed s t 0xc8 (pcAt 0x38bf) ∧ CertStep s t :=
  Checked.direct h w 0xc8 0x38bf 0xffffc809 rfl rfl rfl rfl (by decide)

theorem x38bf (h : CertCursor rootCode origin s 0x38bf) :
    ∃ t, CertCursor rootCode origin t 0x38c5 ∧
      gpr t = gpr s ∧
      cond t 7 = !decide ((gpr s 0).toNat ≤ ((0x100000 : Word)).toNat) := by
  obtain ⟨t,go,e⟩ := certExec h 0x38c5
    (cmp_rax_imm32_effect_step 0x1000038bf 0x48 0x100000 (by decide))
    (cmp_rax_imm32_effect_exact 0x1000038bf 0x48 0x100000 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (gpr s 0) ((0x100000 : Word)) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_7,f,Refine.cmpSpec_CF,cmpSpec_ZF,Refine.toNat_lt_or_beq]

theorem x38c5 [DataModel σ] (h : CertCursor rootCode origin s 0x38c5) :
    ∃ t, CertCursor rootCode origin t (if cond s 7 then 0x3fa6 else 0x38cb) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 7 then 0x3fa6 else 0x38cb)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000038c5)
      (jcc_rel32_effect_step 0x1000038c5 7 0x6db) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000038c5)
      (jcc_rel32_effect_exact 0x1000038c5 7 0x6db) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 7 then pcAt 0x3fa6 else pcAt 0x38cb) = _; cases cond s 7 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x38cb (h : CertCursor rootCode origin s 0x38cb) :
    ∃ t, CertCursor rootCode origin t 0x38ce ∧
      gpr t = setReg (gpr s) 1 (gpr s 12) := by
  obtain ⟨t,go,e⟩ := certExec h 0x38ce
    (mov_r64_r64_effect_step 0x1000038cb 0x4c 0xe1 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x1000038cb 0x4c 0xe1 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem x38ce [DataModel σ] (h : CertCursor rootCode origin s 0x38ce) (rd : DataReadable s (gpr s 5 + (-456#64)) 4) :
    ∃ t, CertCursor rootCode origin t 0x38d4 ∧
      gpr t = setReg (gpr s) 0 ((memLoad s.external (gpr s 5 + (-456#64)) 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x38d4
    (mov_r32_m32_low_effect_step_data 0x1000038ce 0 (.base 5 (.d32 0xfffffe38)) (by decide) (by decide) (by decide))
    (mov_r32_m32_low_effect_exact_data 0x1000038ce 0 (.base 5 (.d32 0xfffffe38)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem x38d4 (h : CertCursor rootCode origin s 0x38d4) :
    ∃ t, CertCursor rootCode origin t 0x38d8 ∧
      gpr t = setReg (gpr s) 0 ((gpr s 0 + (gpr s 0 <<< (2 : Nat)) + 0)) := by
  obtain ⟨t,go,e⟩ := certExec h 0x38d8
    (lea_r64_effect_step 0x1000038d4 0x48 (by decide) 0 (.sib 0 (some 0) 2 .none) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x1000038d4 0x48 (by decide) 0 (.sib 0 (some 0) 2 .none) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem x38d8 [DataModel σ] (h : CertCursor rootCode origin s 0x38d8) (rd : DataReadable s (gpr s 12 + (gpr s 0 <<< (2 : Nat)) + 0) 4) :
    ∃ t, CertCursor rootCode origin t 0x38dd ∧
      gpr t = gpr s ∧
      cond t 5 = !(memLoad s.external (gpr s 12 + (gpr s 0 <<< (2 : Nat)) + 0) 32 == (0x3 : BitVec 32)) := by
  obtain ⟨t,go,e⟩ := certExec h 0x38dd
    (cmp_m32_imm8_rex_effect_step_data 0x1000038d8 0x41 (by decide) (.sib 12 (some 0) 2 .none) (by decide) (by decide) (by decide) 0x3)
    (cmp_m32_imm8_rex_effect_exact_data 0x1000038d8 0x41 (by decide) (.sib 12 (some 0) 2 .none) (by decide) (by decide) (by decide) 0x3)
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (memLoad s.external (gpr s 12 + (gpr s 0 <<< (2 : Nat)) + 0) 32) ((0x3 : BitVec 32)) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

theorem x38dd [DataModel σ] (h : CertCursor rootCode origin s 0x38dd) :
    ∃ t, CertCursor rootCode origin t (if cond s 5 then 0x3fa6 else 0x38e3) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 5 then 0x3fa6 else 0x38e3)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000038dd)
      (jcc_rel32_effect_step 0x1000038dd 5 0x6c3) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000038dd)
      (jcc_rel32_effect_exact 0x1000038dd 5 0x6c3) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0x3fa6 else pcAt 0x38e3) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x38e3 [DataModel σ] (h : CertCursor rootCode origin s 0x38e3) (rd : DataReadable s (gpr s 1 + (gpr s 0 <<< (2 : Nat)) + 0xc) 4) :
    ∃ t, CertCursor rootCode origin t 0x38e7 ∧
      gpr t = setReg (gpr s) 7 ((memLoad s.external (gpr s 1 + (gpr s 0 <<< (2 : Nat)) + 0xc) 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x38e7
    (mov_r32_m32_low_effect_step_data 0x1000038e3 7 (.sib 1 (some 0) 2 (.d8 0xc)) (by decide) (by decide) (by decide))
    (mov_r32_m32_low_effect_exact_data 0x1000038e3 7 (.sib 1 (some 0) 2 (.d8 0xc)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem x38e7 (h : CertCursor rootCode origin s 0x38e7) :
    ∃ t, CertCursor rootCode origin t 0x38ee ∧
      gpr t = setReg (gpr s) 0 (0x1009e7770) := by
  obtain ⟨t,go,e⟩ := certExec h 0x38ee
    (lea_r64_effect_step 0x1000038e7 0x48 (by decide) 0 (.rip 0x9e3e82) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x1000038e7 0x48 (by decide) 0 (.rip 0x9e3e82) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem x38ee (h : CertCursor rootCode origin s 0x38ee) :
    ∃ t, CertCursor rootCode origin t 0x38f1 ∧
      gpr t = setReg (gpr s) 7 (gpr s 7 + gpr s 0) := by
  obtain ⟨t,go,e⟩ := certExec h 0x38f1
    (add_r64_r64_effect_step 0x1000038ee 0x48 0xc7 (by decide) (by decide))
    (add_r64_r64_effect_exact 0x1000038ee 0x48 0xc7 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.flags,.rip]; simp; exact ne) rfl

theorem x38f1 (h : CertCursor rootCode origin s 0x38f1) :
    ∃ t, CertCursor rootCode origin t 0x38f4 ∧
      gpr t = setReg (gpr s) 6 (gpr s 13) := by
  obtain ⟨t,go,e⟩ := certExec h 0x38f4
    (mov_r64_r64_effect_step 0x1000038f1 0x4c 0xee (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x1000038f1 0x4c 0xee (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem x38f4 [DataModel σ] [StackModel σ] (h : Binary.Site rootCode s 0x38f4)
    (w : DataWritable s (pushAddr s) 8) : ∃ t, Pushed s t 0xe0 (pcAt 0x38f9) ∧ CertStep s t :=
  Checked.direct h w 0xe0 0x38f9 0xffffc7e7 rfl rfl rfl rfl (by decide)

theorem x38f9 (h : CertCursor rootCode origin s 0x38f9) :
    ∃ t, CertCursor rootCode origin t 0x38fc ∧
      gpr t = setReg (gpr s) 1 (gpr s 12) := by
  obtain ⟨t,go,e⟩ := certExec h 0x38fc
    (mov_r64_r64_effect_step 0x1000038f9 0x4c 0xe1 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x1000038f9 0x4c 0xe1 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem x38fc (h : CertCursor rootCode origin s 0x38fc) :
    ∃ t, CertCursor rootCode origin t 0x38fe ∧
      gpr t = gpr s ∧
      cond t 5 = !(dword s 0 == 0) := by
  obtain ⟨t,go,e⟩ := certExec h 0x38fe
    (test_r32_r32_effect_step 0x1000038fc 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x1000038fc 0xc0 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((dword s 0 &&& dword s 0) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_5,f,BitVec.and_self]

theorem x38fe [DataModel σ] (h : CertCursor rootCode origin s 0x38fe) :
    ∃ t, CertCursor rootCode origin t (if cond s 5 then 0x3fa6 else 0x3904) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 5 then 0x3fa6 else 0x3904)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000038fe)
      (jcc_rel32_effect_step 0x1000038fe 5 0x6a2) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000038fe)
      (jcc_rel32_effect_exact 0x1000038fe 5 0x6a2) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0x3fa6 else pcAt 0x3904) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x3904 [DataModel σ] (h : CertCursor rootCode origin s 0x3904) (rd : DataReadable s (gpr s 5 + (-452#64)) 4) :
    ∃ t, CertCursor rootCode origin t 0x390a ∧
      gpr t = setReg (gpr s) 0 ((memLoad s.external (gpr s 5 + (-452#64)) 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x390a
    (mov_r32_m32_low_effect_step_data 0x100003904 0 (.base 5 (.d32 0xfffffe3c)) (by decide) (by decide) (by decide))
    (mov_r32_m32_low_effect_exact_data 0x100003904 0 (.base 5 (.d32 0xfffffe3c)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem x390a (h : CertCursor rootCode origin s 0x390a) :
    ∃ t, CertCursor rootCode origin t 0x390d ∧
      gpr t = gpr s ∧
      cond t 4 = (gpr s 0 == 0) := by
  obtain ⟨t,go,e⟩ := certExec h 0x390d
    (test_r64_r64_effect_step 0x10000390a 0x48 0xc0 (by decide) (by decide))
    (test_r64_r64_effect_exact 0x10000390a 0x48 0xc0 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((gpr s 0 &&& gpr s 0) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,f,BitVec.and_self]

theorem x390d [DataModel σ] (h : CertCursor rootCode origin s 0x390d) :
    ∃ t, CertCursor rootCode origin t (if cond s 4 then 0x391d else 0x390f) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 4 then 0x391d else 0x390f)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000390d)
      (jcc_rel8_effect_step 0x10000390d 4 0xe) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000390d)
      (jcc_rel8_effect_exact 0x10000390d 4 0xe) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x391d else pcAt 0x390f) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x390f (h : CertCursor rootCode origin s 0x390f) :
    ∃ t, CertCursor rootCode origin t 0x3913 ∧
      gpr t = setReg (gpr s) 0 ((gpr s 0 + (gpr s 0 <<< (2 : Nat)) + 0)) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3913
    (lea_r64_effect_step 0x10000390f 0x48 (by decide) 0 (.sib 0 (some 0) 2 .none) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x10000390f 0x48 (by decide) 0 (.sib 0 (some 0) 2 .none) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem x3913 [DataModel σ] (h : CertCursor rootCode origin s 0x3913) (rd : DataReadable s (gpr s 1 + (gpr s 0 <<< (2 : Nat)) + 0) 4) :
    ∃ t, CertCursor rootCode origin t 0x3917 ∧
      gpr t = gpr s ∧
      cond t 5 = !(memLoad s.external (gpr s 1 + (gpr s 0 <<< (2 : Nat)) + 0) 32 == (0x1 : BitVec 32)) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3917
    (cmp_m32_imm8_effect_step_data 0x100003913 (.sib 1 (some 0) 2 .none) (by decide) (by decide) (by decide) 0x1)
    (cmp_m32_imm8_effect_exact_data 0x100003913 (.sib 1 (some 0) 2 .none) (by decide) (by decide) (by decide) 0x1)
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (memLoad s.external (gpr s 1 + (gpr s 0 <<< (2 : Nat)) + 0) 32) ((0x1 : BitVec 32)) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

theorem x3917 [DataModel σ] (h : CertCursor rootCode origin s 0x3917) :
    ∃ t, CertCursor rootCode origin t (if cond s 5 then 0x3fa6 else 0x391d) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 5 then 0x3fa6 else 0x391d)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100003917)
      (jcc_rel32_effect_step 0x100003917 5 0x689) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100003917)
      (jcc_rel32_effect_exact 0x100003917 5 0x689) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0x3fa6 else pcAt 0x391d) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x391d [DataModel σ] (h : CertCursor rootCode origin s 0x391d) (rd : DataReadable s (gpr s 5 + (-448#64)) 4) :
    ∃ t, CertCursor rootCode origin t 0x3923 ∧
      gpr t = setReg (gpr s) 0 ((memLoad s.external (gpr s 5 + (-448#64)) 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3923
    (mov_r32_m32_low_effect_step_data 0x10000391d 0 (.base 5 (.d32 0xfffffe40)) (by decide) (by decide) (by decide))
    (mov_r32_m32_low_effect_exact_data 0x10000391d 0 (.base 5 (.d32 0xfffffe40)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem x3923 (h : CertCursor rootCode origin s 0x3923) :
    ∃ t, CertCursor rootCode origin t 0x3926 ∧
      gpr t = gpr s ∧
      cond t 4 = (gpr s 0 == 0) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3926
    (test_r64_r64_effect_step 0x100003923 0x48 0xc0 (by decide) (by decide))
    (test_r64_r64_effect_exact 0x100003923 0x48 0xc0 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((gpr s 0 &&& gpr s 0) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,f,BitVec.and_self]

theorem x3926 [DataModel σ] (h : CertCursor rootCode origin s 0x3926) :
    ∃ t, CertCursor rootCode origin t (if cond s 4 then 0x3936 else 0x3928) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 4 then 0x3936 else 0x3928)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100003926)
      (jcc_rel8_effect_step 0x100003926 4 0xe) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100003926)
      (jcc_rel8_effect_exact 0x100003926 4 0xe) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x3936 else pcAt 0x3928) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x3928 (h : CertCursor rootCode origin s 0x3928) :
    ∃ t, CertCursor rootCode origin t 0x392c ∧
      gpr t = setReg (gpr s) 0 ((gpr s 0 + (gpr s 0 <<< (2 : Nat)) + 0)) := by
  obtain ⟨t,go,e⟩ := certExec h 0x392c
    (lea_r64_effect_step 0x100003928 0x48 (by decide) 0 (.sib 0 (some 0) 2 .none) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100003928 0x48 (by decide) 0 (.sib 0 (some 0) 2 .none) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem x392c [DataModel σ] (h : CertCursor rootCode origin s 0x392c) (rd : DataReadable s (gpr s 1 + (gpr s 0 <<< (2 : Nat)) + 0) 4) :
    ∃ t, CertCursor rootCode origin t 0x3930 ∧
      gpr t = gpr s ∧
      cond t 5 = !(memLoad s.external (gpr s 1 + (gpr s 0 <<< (2 : Nat)) + 0) 32 == (0x5 : BitVec 32)) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3930
    (cmp_m32_imm8_effect_step_data 0x10000392c (.sib 1 (some 0) 2 .none) (by decide) (by decide) (by decide) 0x5)
    (cmp_m32_imm8_effect_exact_data 0x10000392c (.sib 1 (some 0) 2 .none) (by decide) (by decide) (by decide) 0x5)
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (memLoad s.external (gpr s 1 + (gpr s 0 <<< (2 : Nat)) + 0) 32) ((0x5 : BitVec 32)) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

theorem x3930 [DataModel σ] (h : CertCursor rootCode origin s 0x3930) :
    ∃ t, CertCursor rootCode origin t (if cond s 5 then 0x3fa6 else 0x3936) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 5 then 0x3fa6 else 0x3936)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100003930)
      (jcc_rel32_effect_step 0x100003930 5 0x670) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100003930)
      (jcc_rel32_effect_exact 0x100003930 5 0x670) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0x3fa6 else pcAt 0x3936) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked.Project
