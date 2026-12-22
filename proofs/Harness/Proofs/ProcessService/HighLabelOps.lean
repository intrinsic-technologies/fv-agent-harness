import Harness.Proofs.ServiceDecodeLabelOps
import Harness.Proofs.ProcessService.HighHistoryFrame
import Harness.Proofs.HighResponseScope

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

namespace JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked.Label
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open _root_.JobChannel.Harness
open Transport

variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u origin : X86.State σ}

theorem x46de [DataModel σ] [StackModel σ] (h : Binary.Site labelCode s 0x46de)
    (w : DataWritable s (pushAddr s) 8) : ∃ t, Pushed s t 0x46df (gpr s 5) ∧ CertStep s t := by
  obtain ⟨t,p⟩ := Decode.x46de h w
  exact ⟨t,p,certRecord h
    (push_r64_effect_step_data 0x1000046de 0x55 (by decide))
    (push_r64_effect_exact_data 0x1000046de 0x55 (by decide))
    ⟨h.rip,w⟩ rfl rfl p.step (by rw [p.rip]; decide)⟩

theorem x46df (h : CertCursor labelCode origin s 0x46df) :
    ∃ t, CertCursor labelCode origin t 0x46e2 ∧
      gpr t = setReg (gpr s) 5 (gpr s 4) := by
  obtain ⟨t,go,e⟩ := certExec h 0x46e2
    (mov_r64_r64_effect_step 0x1000046df 0x48 0xe5 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x1000046df 0x48 0xe5 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 5) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 5,.rip]; simp; exact ne) rfl

theorem x46e2 [DataModel σ] [StackModel σ] (h : Binary.Site labelCode s 0x46e2)
    (w : DataWritable s (pushAddr s) 8) : ∃ t, Pushed s t 0x46e3 (gpr s 3) ∧ CertStep s t := by
  obtain ⟨t,p⟩ := Decode.x46e2 h w
  exact ⟨t,p,certRecord h
    (push_r64_effect_step_data 0x1000046e2 0x53 (by decide))
    (push_r64_effect_exact_data 0x1000046e2 0x53 (by decide))
    ⟨h.rip,w⟩ rfl rfl p.step (by rw [p.rip]; decide)⟩

theorem x46e3 [DataModel σ] [StackModel σ] (h : Binary.Site labelCode s 0x46e3)
    (w : DataWritable s (pushAddr s) 8) : ∃ t, Pushed s t 0x46e4 (gpr s 0) ∧ CertStep s t := by
  obtain ⟨t,p⟩ := Decode.x46e3 h w
  exact ⟨t,p,certRecord h
    (push_r64_effect_step_data 0x1000046e3 0x50 (by decide))
    (push_r64_effect_exact_data 0x1000046e3 0x50 (by decide))
    ⟨h.rip,w⟩ rfl rfl p.step (by rw [p.rip]; decide)⟩

theorem x46e4 (h : CertCursor labelCode origin s 0x46e4) :
    ∃ t, CertCursor labelCode origin t 0x46e6 ∧
      gpr t = setReg (gpr s) 3 ((dword s 6).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x46e6
    (mov_r32_r32_effect_step 0x1000046e4 0xf3 (by decide))
    (mov_r32_r32_effect_exact 0x1000046e4 0xf3 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 3) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 3,.rip]; simp; exact ne) rfl

theorem x46e6 (h : CertCursor labelCode origin s 0x46e6) :
    ∃ t, CertCursor labelCode origin t 0x46e8 ∧
      gpr t = setReg (gpr s) 0 ((dword s 7).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x46e8
    (mov_r32_r32_effect_step 0x1000046e6 0xf8 (by decide))
    (mov_r32_r32_effect_exact 0x1000046e6 0xf8 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem x46e8 (h : CertCursor labelCode origin s 0x46e8) :
    ∃ t, CertCursor labelCode origin t 0x46ec ∧
      gpr t = setReg (gpr s) 1 ((gpr s 0 + (gpr s 0 <<< (2 : Nat)) + 0)) := by
  obtain ⟨t,go,e⟩ := certExec h 0x46ec
    (lea_r64_effect_step 0x1000046e8 0x48 (by decide) 1 (.sib 0 (some 0) 2 .none) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x1000046e8 0x48 (by decide) 1 (.sib 0 (some 0) 2 .none) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem x46ec (h : CertCursor labelCode origin s 0x46ec) :
    ∃ t, CertCursor labelCode origin t 0x46f3 ∧
      gpr t = setReg (gpr s) 6 (0x1008a7750) := by
  obtain ⟨t,go,e⟩ := certExec h 0x46f3
    (lea_r64_effect_step 0x1000046ec 0x48 (by decide) 6 (.rip 0x8a305d) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x1000046ec 0x48 (by decide) 6 (.rip 0x8a305d) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem x46f3 (h : CertCursor labelCode origin s 0x46f3) :
    ∃ t, CertCursor labelCode origin t 0x46f5 ∧
      gpr t = setReg (gpr s) 0 ((dword s 0 ^^^ dword s 0).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x46f5
    (xor_r32_r32_effect_step 0x1000046f3 0xc0 (by decide))
    (xor_r32_r32_effect_exact 0x1000046f3 0xc0 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem x46f5 [DataModel σ] (h : CertCursor labelCode origin s 0x46f5) (rd : DataReadable s (gpr s 6 + (gpr s 1 <<< (2 : Nat)) + 0) 4) :
    ∃ t, CertCursor labelCode origin t 0x46f9 ∧
      gpr t = gpr s ∧
      cond t 5 = !(memLoad s.external (gpr s 6 + (gpr s 1 <<< (2 : Nat)) + 0) 32 == (0x3 : BitVec 32)) := by
  obtain ⟨t,go,e⟩ := certExec h 0x46f9
    (cmp_m32_imm8_effect_step_data 0x1000046f5 (.sib 6 (some 1) 2 .none) (by decide) (by decide) (by decide) 0x3)
    (cmp_m32_imm8_effect_exact_data 0x1000046f5 (.sib 6 (some 1) 2 .none) (by decide) (by decide) (by decide) 0x3)
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (memLoad s.external (gpr s 6 + (gpr s 1 <<< (2 : Nat)) + 0) 32) ((0x3 : BitVec 32)) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

theorem x46f9 [DataModel σ] (h : CertCursor labelCode origin s 0x46f9) :
    ∃ t, CertCursor labelCode origin t (if cond s 5 then 0x4725 else 0x46fb) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 5 then 0x4725 else 0x46fb)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000046f9)
      (jcc_rel8_effect_step 0x1000046f9 5 0x2a) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000046f9)
      (jcc_rel8_effect_exact 0x1000046f9 5 0x2a) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0x4725 else pcAt 0x46fb) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x46fb [DataModel σ] (h : CertCursor labelCode origin s 0x46fb) (rd : DataReadable s (gpr s 6 + (gpr s 1 <<< (2 : Nat)) + 0xc) 4) :
    ∃ t, CertCursor labelCode origin t 0x46ff ∧
      gpr t = setReg (gpr s) 1 ((memLoad s.external (gpr s 6 + (gpr s 1 <<< (2 : Nat)) + 0xc) 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x46ff
    (mov_r32_m32_low_effect_step_data 0x1000046fb 1 (.sib 6 (some 1) 2 (.d8 0xc)) (by decide) (by decide) (by decide))
    (mov_r32_m32_low_effect_exact_data 0x1000046fb 1 (.sib 6 (some 1) 2 (.d8 0xc)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem x46ff (h : CertCursor labelCode origin s 0x46ff) :
    ∃ t, CertCursor labelCode origin t 0x4706 ∧
      gpr t = setReg (gpr s) 7 (0x1009e7770) := by
  obtain ⟨t,go,e⟩ := certExec h 0x4706
    (lea_r64_effect_step 0x1000046ff 0x48 (by decide) 7 (.rip 0x9e306a) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x1000046ff 0x48 (by decide) 7 (.rip 0x9e306a) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem x4706 (h : CertCursor labelCode origin s 0x4706) :
    ∃ t, CertCursor labelCode origin t 0x4708 ∧
      gpr t = gpr s ∧
      cond t 5 = !(dword s 2 == 0) := by
  obtain ⟨t,go,e⟩ := certExec h 0x4708
    (test_r32_r32_effect_step 0x100004706 0xd2 (by decide))
    (test_r32_r32_effect_exact 0x100004706 0xd2 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((dword s 2 &&& dword s 2) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_5,f,BitVec.and_self]

theorem x4708 [DataModel σ] (h : CertCursor labelCode origin s 0x4708) :
    ∃ t, CertCursor labelCode origin t (if cond s 5 then 0x4710 else 0x470a) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 5 then 0x4710 else 0x470a)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100004708)
      (jcc_rel8_effect_step 0x100004708 5 0x6) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100004708)
      (jcc_rel8_effect_exact 0x100004708 5 0x6) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0x4710 else pcAt 0x470a) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x470a [DataModel σ] (h : CertCursor labelCode origin s 0x470a) (rd : DataReadable s (gpr s 1 + (gpr s 7 <<< (0 : Nat)) + 0) 1) :
    ∃ t, CertCursor labelCode origin t 0x470e ∧
      gpr t = gpr s ∧
      cond t 4 = (memLoad s.external (gpr s 1 + (gpr s 7 <<< (0 : Nat)) + 0) 8 == (0x0 : BitVec 8)) := by
  obtain ⟨t,go,e⟩ := certExec h 0x470e
    (cmp_m8_imm8_effect_step_data 0x10000470a (.sib 1 (some 7) 0 .none) (by decide) (by decide) (by decide) 0x0)
    (cmp_m8_imm8_effect_exact_data 0x10000470a (.sib 1 (some 7) 0 .none) (by decide) (by decide) (by decide) 0x0)
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (memLoad s.external (gpr s 1 + (gpr s 7 <<< (0 : Nat)) + 0) 8) ((0x0 : BitVec 8)) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF]

theorem x470e [DataModel σ] (h : CertCursor labelCode origin s 0x470e) :
    ∃ t, CertCursor labelCode origin t (if cond s 4 then 0x4725 else 0x4710) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 4 then 0x4725 else 0x4710)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000470e)
      (jcc_rel8_effect_step 0x10000470e 4 0x15) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000470e)
      (jcc_rel8_effect_exact 0x10000470e 4 0x15) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x4725 else pcAt 0x4710) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x4710 (h : CertCursor labelCode origin s 0x4710) :
    ∃ t, CertCursor labelCode origin t 0x4713 ∧
      gpr t = setReg (gpr s) 7 (gpr s 7 + gpr s 1) := by
  obtain ⟨t,go,e⟩ := certExec h 0x4713
    (add_r64_r64_effect_step 0x100004710 0x48 0xcf (by decide) (by decide))
    (add_r64_r64_effect_exact 0x100004710 0x48 0xcf (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.flags,.rip]; simp; exact ne) rfl

theorem x4713 [DataModel σ] [StackModel σ] (h : Binary.Site labelCode s 0x4713)
    (w : DataWritable s (pushAddr s) 8) : ∃ t, Pushed s t 0xc8 (pcAt 0x4718) ∧ CertStep s t :=
  Checked.direct h w 0xc8 0x4718 0xffffb9b0 rfl rfl rfl rfl (by decide)

theorem x4718 (h : CertCursor labelCode origin s 0x4718) :
    ∃ t, CertCursor labelCode origin t 0x471b ∧
      gpr t = setReg (gpr s) 1 (gpr s 0) := by
  obtain ⟨t,go,e⟩ := certExec h 0x471b
    (mov_r64_r64_effect_step 0x100004718 0x48 0xc1 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100004718 0x48 0xc1 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem x471b (h : CertCursor labelCode origin s 0x471b) :
    ∃ t, CertCursor labelCode origin t 0x471d ∧
      gpr t = setReg (gpr s) 2 ((dword s 3).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x471d
    (mov_r32_r32_effect_step 0x10000471b 0xda (by decide))
    (mov_r32_r32_effect_exact 0x10000471b 0xda (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem x471d (h : CertCursor labelCode origin s 0x471d) :
    ∃ t, CertCursor labelCode origin t 0x471f ∧
      gpr t = setReg (gpr s) 0 ((dword s 0 ^^^ dword s 0).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x471f
    (xor_r32_r32_effect_step 0x10000471d 0xc0 (by decide))
    (xor_r32_r32_effect_exact 0x10000471d 0xc0 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem x471f (h : CertCursor labelCode origin s 0x471f) :
    ∃ t, CertCursor labelCode origin t 0x4722 ∧
      gpr t = gpr s ∧
      cond t 6 = decide ((gpr s 1).toNat ≤ (gpr s 2).toNat) := by
  obtain ⟨t,go,e⟩ := certExec h 0x4722
    (cmp_r64_r64_effect_step 0x10000471f 0x48 0xd1 (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x10000471f 0x48 0xd1 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (gpr s 1) (gpr s 2) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_6,f,Refine.cmpSpec_CF,cmpSpec_ZF,Refine.toNat_lt_or_beq]

theorem x4722 (h : CertCursor labelCode origin s 0x4722) :
    ∃ t, CertCursor labelCode origin t 0x4725 ∧
      gpr t = setReg (gpr s) 0 (mergeGPR 8 (if cond s 6 then 1 else 0) (gpr s 0)) := by
  obtain ⟨t,go,e⟩ := certExec h 0x4725
    (X86Proofs.Lift.StepEffect.atFlags fun c => (setcc_r8_effect_step 0x100004722 6 0xc0 (by decide) (by decide) c))
    (X86Proofs.Lift.StepExact.atFlags fun c => (setcc_r8_effect_exact 0x100004722 6 0xc0 (by decide) (by decide) c))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem x4725 (h : CertCursor labelCode origin s 0x4725) :
    ∃ t, CertCursor labelCode origin t 0x4729 ∧
      gpr t = setReg (gpr s) 4 (gpr s 4 + 0x8) := by
  obtain ⟨t,go,e⟩ := certExec h 0x4729
    (add_r64_imm8_effect_step 0x100004725 0x48 0xc4 0x8 (by decide) (by decide) (by decide))
    (add_r64_imm8_effect_exact 0x100004725 0x48 0xc4 0x8 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 4) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 4,.flags,.rip]; simp; exact ne) rfl

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked.Label
