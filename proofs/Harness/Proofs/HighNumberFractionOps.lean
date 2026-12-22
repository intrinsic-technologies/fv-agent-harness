import Harness.Proofs.HighResponseFrame

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

namespace JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked.Numeric
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open _root_.JobChannel.Harness
open Transport

variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u origin : X86.State σ}

theorem x34ea (h : CertCursor decimalCode origin s 0x34ea) :
    ∃ t, CertCursor decimalCode origin t 0x34ed ∧
      gpr t = setReg (gpr s) 0 (gpr s 9) := by
  obtain ⟨t,go,e⟩ := certExec h 0x34ed
    (mov_r64_r64_effect_step 0x1000034ea 0x4c 0xc8 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x1000034ea 0x4c 0xc8 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem x34ed (h : CertCursor decimalCode origin s 0x34ed) :
    ∃ t, CertCursor decimalCode origin t 0x34f0 ∧
      gpr t = gpr s ∧
      cond t 4 = (gpr s 7 == gpr s 9) := by
  obtain ⟨t,go,e⟩ := certExec h 0x34f0
    (cmp_r64_r64_effect_step 0x1000034ed 0x4c 0xcf (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x1000034ed 0x4c 0xcf (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (gpr s 7) (gpr s 9) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF]

theorem x34f0 [DataModel σ] (h : CertCursor decimalCode origin s 0x34f0) :
    ∃ t, CertCursor decimalCode origin t (if cond s 4 then 0x35bf else 0x34f6) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 4 then 0x35bf else 0x34f6)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000034f0)
      (jcc_rel32_effect_step 0x1000034f0 4 0xc9) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000034f0)
      (jcc_rel32_effect_exact 0x1000034f0 4 0xc9) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x35bf else pcAt 0x34f6) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x34f6 [DataModel σ] (h : CertCursor decimalCode origin s 0x34f6) (rd : DataReadable s (gpr s 7 + 0) 1) :
    ∃ t, CertCursor decimalCode origin t 0x34f9 ∧
      gpr t = setReg (gpr s) 12 (mergeGPR 8 (memLoad s.external (gpr s 7 + 0) 8) (gpr s 12)) := by
  obtain ⟨t,go,e⟩ := certExec h 0x34f9
    (mov_r8_m8_rex_effect_step_data 0x1000034f6 0x44 (by decide) 4 (.base 7 .none) (by decide) (by decide) (by decide))
    (mov_r8_m8_rex_effect_exact_data 0x1000034f6 0x44 (by decide) 4 (.base 7 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 12) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 12,.rip]; simp; exact ne) rfl

theorem x34f9 (h : CertCursor decimalCode origin s 0x34f9) :
    ∃ t, CertCursor decimalCode origin t 0x34fd ∧
      gpr t = gpr s ∧
      cond t 5 = !(octet s 12 == (0x2e : BitVec 8)) := by
  obtain ⟨t,go,e⟩ := certExec h 0x34fd
    (cmp_r8_imm8_rex_effect_step 0x1000034f9 0x41 0xfc 0x2e (by decide) (by decide) (by decide))
    (cmp_r8_imm8_rex_effect_exact 0x1000034f9 0x41 0xfc 0x2e (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (octet s 12) ((0x2e : BitVec 8)) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

theorem x34fd [DataModel σ] (h : CertCursor decimalCode origin s 0x34fd) :
    ∃ t, CertCursor decimalCode origin t (if cond s 5 then 0x3551 else 0x34ff) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 5 then 0x3551 else 0x34ff)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000034fd)
      (jcc_rel8_effect_step 0x1000034fd 5 0x52) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000034fd)
      (jcc_rel8_effect_exact 0x1000034fd 5 0x52) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0x3551 else pcAt 0x34ff) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x34ff (h : CertCursor decimalCode origin s 0x34ff) :
    ∃ t, CertCursor decimalCode origin t 0x3502 ∧
      gpr t = setReg (gpr s) 7 (gpr s 7 + 1) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3502
    (inc_r64_effect_step 0x1000034ff 0x48 0xc7 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x1000034ff 0x48 0xc7 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.flags,.rip]; simp; exact ne) rfl

theorem x3502 [DataModel σ] (h : Binary.Site decimalCode s 0x3502)
    (w : DataWritable s (gpr s 5 + (-88#64)) 8) :
    ∃ t, Checked.PutBlock s t 0x3506 (gpr s 5 + (-88#64)) (gpr s 7) := by
  refine Checked.putBlock (n := 64) h 0x3506 w (gpr s 7)
    (mov_m64_r64_effect_step_data 0x100003502 0x48 (by decide) 7 (.base 5 (.d8 0xa8)) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x100003502 0x48 (by decide) 7 (.base 5 (.d8 0xa8)) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM64R64Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM64R64Effect]) rfl)

theorem x3506 (h : CertCursor decimalCode origin s 0x3506) :
    ∃ t, CertCursor decimalCode origin t 0x3509 ∧
      gpr t = setReg (gpr s) 0 (gpr s 7) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3509
    (mov_r64_r64_effect_step 0x100003506 0x48 0xf8 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100003506 0x48 0xf8 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem x3509 (h : CertCursor decimalCode origin s 0x3509) :
    ∃ t, CertCursor decimalCode origin t 0x350c ∧
      gpr t = gpr s ∧
      cond t 3 = !decide ((gpr s 7).toNat < (gpr s 9).toNat) := by
  obtain ⟨t,go,e⟩ := certExec h 0x350c
    (cmp_r64_r64_effect_step 0x100003509 0x4c 0xcf (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x100003509 0x4c 0xcf (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (gpr s 7) (gpr s 9) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_3,f,Refine.cmpSpec_CF]

theorem x350c [DataModel σ] (h : CertCursor decimalCode origin s 0x350c) :
    ∃ t, CertCursor decimalCode origin t (if cond s 3 then 0x353b else 0x350e) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 3 then 0x353b else 0x350e)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000350c)
      (jcc_rel8_effect_step 0x10000350c 3 0x2d) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000350c)
      (jcc_rel8_effect_exact 0x10000350c 3 0x2d) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 3 then pcAt 0x353b else pcAt 0x350e) = _; cases cond s 3 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x350e [DataModel σ] (h : Binary.Site decimalCode s 0x350e)
    (w : DataWritable s (gpr s 5 + (-56#64)) 8) :
    ∃ t, Checked.PutBlock s t 0x3512 (gpr s 5 + (-56#64)) (gpr s 13) := by
  refine Checked.putBlock (n := 64) h 0x3512 w (gpr s 13)
    (mov_m64_r64_effect_step_data 0x10000350e 0x4c (by decide) 5 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x10000350e 0x4c (by decide) 5 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM64R64Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM64R64Effect]) rfl)

theorem x3512 (h : CertCursor decimalCode origin s 0x3512) :
    ∃ t, CertCursor decimalCode origin t 0x3515 ∧
      gpr t = setReg (gpr s) 13 (gpr s 10) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3515
    (mov_r64_r64_effect_step 0x100003512 0x4d 0xd5 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100003512 0x4d 0xd5 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 13) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 13,.rip]; simp; exact ne) rfl

theorem x3515 (h : CertCursor decimalCode origin s 0x3515) :
    ∃ t, CertCursor decimalCode origin t 0x3518 ∧
      gpr t = setReg (gpr s) 0 (gpr s 7) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3518
    (mov_r64_r64_effect_step 0x100003515 0x48 0xf8 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100003515 0x48 0xf8 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem x3518 [DataModel σ] (h : CertCursor decimalCode origin s 0x3518) (rd : DataReadable s (gpr s 0 + 0) 1) :
    ∃ t, CertCursor decimalCode origin t 0x351b ∧
      gpr t = setReg (gpr s) 10 (mergeGPR 8 (memLoad s.external (gpr s 0 + 0) 8) (gpr s 10)) := by
  obtain ⟨t,go,e⟩ := certExec h 0x351b
    (mov_r8_m8_rex_effect_step_data 0x100003518 0x44 (by decide) 2 (.base 0 .none) (by decide) (by decide) (by decide))
    (mov_r8_m8_rex_effect_exact_data 0x100003518 0x44 (by decide) 2 (.base 0 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 10) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 10,.rip]; simp; exact ne) rfl

theorem x351b (h : CertCursor decimalCode origin s 0x351b) :
    ∃ t, CertCursor decimalCode origin t 0x351f ∧
      gpr t = setReg (gpr s) 10 (mergeGPR 8 (octet s 10 + 0xd0) (gpr s 10)) := by
  obtain ⟨t,go,e⟩ := certExec h 0x351f
    (add_r8_imm8_rex_effect_step 0x10000351b 0x41 0xc2 0xd0 (by decide) (by decide) (by decide))
    (add_r8_imm8_rex_effect_exact 0x10000351b 0x41 0xc2 0xd0 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 10) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 10,.flags,.rip]; simp; exact ne) rfl

theorem x351f (h : CertCursor decimalCode origin s 0x351f) :
    ∃ t, CertCursor decimalCode origin t 0x3523 ∧
      gpr t = gpr s ∧
      cond t 7 = !decide ((octet s 10).toNat ≤ ((0x9 : BitVec 8)).toNat) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3523
    (cmp_r8_imm8_rex_effect_step 0x10000351f 0x41 0xfa 0x9 (by decide) (by decide) (by decide))
    (cmp_r8_imm8_rex_effect_exact 0x10000351f 0x41 0xfa 0x9 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (octet s 10) ((0x9 : BitVec 8)) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_7,f,Refine.cmpSpec_CF,cmpSpec_ZF,Refine.toNat_lt_or_beq]

theorem x3523 [DataModel σ] (h : CertCursor decimalCode origin s 0x3523) :
    ∃ t, CertCursor decimalCode origin t (if cond s 7 then 0x3534 else 0x3525) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 7 then 0x3534 else 0x3525)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100003523)
      (jcc_rel8_effect_step 0x100003523 7 0xf) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100003523)
      (jcc_rel8_effect_exact 0x100003523 7 0xf) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 7 then pcAt 0x3534 else pcAt 0x3525) = _; cases cond s 7 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x3525 (h : CertCursor decimalCode origin s 0x3525) :
    ∃ t, CertCursor decimalCode origin t 0x3528 ∧
      gpr t = setReg (gpr s) 0 (gpr s 0 + 1) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3528
    (inc_r64_effect_step 0x100003525 0x48 0xc0 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x100003525 0x48 0xc0 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem x3528 [DataModel σ] (h : Binary.Site decimalCode s 0x3528)
    (w : DataWritable s (gpr s 5 + (-88#64)) 8) :
    ∃ t, Checked.PutBlock s t 0x352c (gpr s 5 + (-88#64)) (gpr s 0) := by
  refine Checked.putBlock (n := 64) h 0x352c w (gpr s 0)
    (mov_m64_r64_effect_step_data 0x100003528 0x48 (by decide) 0 (.base 5 (.d8 0xa8)) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x100003528 0x48 (by decide) 0 (.base 5 (.d8 0xa8)) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM64R64Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM64R64Effect]) rfl)

theorem x352c (h : CertCursor decimalCode origin s 0x352c) :
    ∃ t, CertCursor decimalCode origin t 0x352f ∧
      gpr t = gpr s ∧
      cond t 5 = !(gpr s 0 == gpr s 9) := by
  obtain ⟨t,go,e⟩ := certExec h 0x352f
    (cmp_r64_r64_effect_step 0x10000352c 0x4c 0xc8 (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x10000352c 0x4c 0xc8 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (gpr s 0) (gpr s 9) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

theorem x352f [DataModel σ] (h : CertCursor decimalCode origin s 0x352f) :
    ∃ t, CertCursor decimalCode origin t (if cond s 5 then 0x3518 else 0x3531) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 5 then 0x3518 else 0x3531)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000352f)
      (jcc_rel8_effect_step 0x10000352f 5 0xe7) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000352f)
      (jcc_rel8_effect_exact 0x10000352f 5 0xe7) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0x3518 else pcAt 0x3531) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x3531 (h : CertCursor decimalCode origin s 0x3531) :
    ∃ t, CertCursor decimalCode origin t 0x3534 ∧
      gpr t = setReg (gpr s) 0 (gpr s 9) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3534
    (mov_r64_r64_effect_step 0x100003531 0x4c 0xc8 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100003531 0x4c 0xc8 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem x3534 (h : CertCursor decimalCode origin s 0x3534) :
    ∃ t, CertCursor decimalCode origin t 0x3537 ∧
      gpr t = setReg (gpr s) 10 (gpr s 13) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3537
    (mov_r64_r64_effect_step 0x100003534 0x4d 0xea (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100003534 0x4d 0xea (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 10) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 10,.rip]; simp; exact ne) rfl

theorem x3537 [DataModel σ] (h : CertCursor decimalCode origin s 0x3537) (rd : DataReadable s (gpr s 5 + (-56#64)) 8) :
    ∃ t, CertCursor decimalCode origin t 0x353b ∧
      gpr t = setReg (gpr s) 13 (memLoad s.external (gpr s 5 + (-56#64)) 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x353b
    (mov_r64_m64_effect_step_data 0x100003537 0x4c (by decide) 5 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x100003537 0x4c (by decide) 5 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 13) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 13,.rip]; simp; exact ne) rfl

theorem x353b (h : CertCursor decimalCode origin s 0x353b) :
    ∃ t, CertCursor decimalCode origin t 0x353d ∧
      gpr t = gpr s ∧
      cond t 4 = (dword s 0 == dword s 7) := by
  obtain ⟨t,go,e⟩ := certExec h 0x353d
    (cmp_r32_r32_effect_step 0x10000353b 0xf8 (by decide))
    (cmp_r32_r32_effect_exact 0x10000353b 0xf8 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 0) (dword s 7) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF]

theorem x353d [DataModel σ] (h : CertCursor decimalCode origin s 0x353d) :
    ∃ t, CertCursor decimalCode origin t (if cond s 4 then 0x3fa6 else 0x3543) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 4 then 0x3fa6 else 0x3543)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000353d)
      (jcc_rel32_effect_step 0x10000353d 4 0xa63) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000353d)
      (jcc_rel32_effect_exact 0x10000353d 4 0xa63) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x3fa6 else pcAt 0x3543) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x3543 (h : CertCursor decimalCode origin s 0x3543) :
    ∃ t, CertCursor decimalCode origin t 0x3546 ∧
      gpr t = gpr s ∧
      cond t 4 = (gpr s 0 == gpr s 9) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3546
    (cmp_r64_r64_effect_step 0x100003543 0x4c 0xc8 (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x100003543 0x4c 0xc8 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (gpr s 0) (gpr s 9) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF]

theorem x3546 [DataModel σ] (h : CertCursor decimalCode origin s 0x3546) :
    ∃ t, CertCursor decimalCode origin t (if cond s 4 then 0x35de else 0x354c) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 4 then 0x35de else 0x354c)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100003546)
      (jcc_rel32_effect_step 0x100003546 4 0x92) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100003546)
      (jcc_rel32_effect_exact 0x100003546 4 0x92) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x35de else pcAt 0x354c) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x354c [DataModel σ] (h : CertCursor decimalCode origin s 0x354c) (rd : DataReadable s (gpr s 0 + 0) 1) :
    ∃ t, CertCursor decimalCode origin t 0x354f ∧
      gpr t = setReg (gpr s) 7 (mergeGPR 8 (memLoad s.external (gpr s 0 + 0) 8) (gpr s 7)) := by
  obtain ⟨t,go,e⟩ := certExec h 0x354f
    (mov_r8_m8_rex_effect_step_data 0x10000354c 0x40 (by decide) 7 (.base 0 .none) (by decide) (by decide) (by decide))
    (mov_r8_m8_rex_effect_exact_data 0x10000354c 0x40 (by decide) 7 (.base 0 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem x354f [DataModel σ] [StackModel σ] (h : CertCursor decimalCode origin s 0x354f) :
    ∃ t, CertCursor decimalCode origin t 0x3557 ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h 0x3557
    (jmp_rel8_effect_step_data 0x10000354f 0x6 (Nat.lt_of_lt_of_le (by decide) h.wide))
    (jmp_rel8_effect_exact_data 0x10000354f 0x6 (Nat.lt_of_lt_of_le (by decide) h.wide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x3551 (h : CertCursor decimalCode origin s 0x3551) :
    ∃ t, CertCursor decimalCode origin t 0x3554 ∧
      gpr t = setReg (gpr s) 0 (gpr s 7) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3554
    (mov_r64_r64_effect_step 0x100003551 0x48 0xf8 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100003551 0x48 0xf8 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem x3554 (h : CertCursor decimalCode origin s 0x3554) :
    ∃ t, CertCursor decimalCode origin t 0x3557 ∧
      gpr t = setReg (gpr s) 7 ((dword s 12).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3557
    (mov_r32_r32_rex_effect_step 0x100003554 0x44 0xe7 (by decide) (by decide))
    (mov_r32_r32_rex_effect_exact 0x100003554 0x44 0xe7 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem x3557 (h : CertCursor decimalCode origin s 0x3557) :
    ∃ t, CertCursor decimalCode origin t 0x355b ∧
      gpr t = setReg (gpr s) 7 (((octet s 7).setWidth 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x355b
    (movzx_r32_r8_rex_effect_step 0x100003557 0x40 (by decide) 0xff (by decide))
    (movzx_r32_r8_rex_effect_exact 0x100003557 0x40 (by decide) 0xff (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem x355b (h : CertCursor decimalCode origin s 0x355b) :
    ∃ t, CertCursor decimalCode origin t 0x355e ∧
      gpr t = setReg (gpr s) 7 ((dword s 7 ||| 0x20).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x355e
    (or_r32_imm8_effect_step 0x10000355b 0xcf 0x20 (by decide) (by decide))
    (or_r32_imm8_effect_exact 0x10000355b 0xcf 0x20 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.flags,.rip]; simp; exact ne) rfl

theorem x355e (h : CertCursor decimalCode origin s 0x355e) :
    ∃ t, CertCursor decimalCode origin t 0x3561 ∧
      gpr t = gpr s ∧
      cond t 5 = !(dword s 7 == (0x65 : BitVec 32)) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3561
    (cmp_r32_imm8_effect_step 0x10000355e 0xff 0x65 (by decide) (by decide))
    (cmp_r32_imm8_effect_exact 0x10000355e 0xff 0x65 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 7) ((0x65 : BitVec 32)) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

theorem x3561 [DataModel σ] (h : CertCursor decimalCode origin s 0x3561) :
    ∃ t, CertCursor decimalCode origin t (if cond s 5 then 0x35b4 else 0x3563) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 5 then 0x35b4 else 0x3563)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100003561)
      (jcc_rel8_effect_step 0x100003561 5 0x51) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100003561)
      (jcc_rel8_effect_exact 0x100003561 5 0x51) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0x35b4 else pcAt 0x3563) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked.Numeric
