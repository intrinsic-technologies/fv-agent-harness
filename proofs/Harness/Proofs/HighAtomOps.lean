import Harness.Proofs.HighResponseFrame

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000

namespace JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked.AtomWalk
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open _root_.JobChannel.Harness
open Transport

variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u origin : X86.State σ}

theorem x3335 [DataModel σ] (h : CertCursor atomCode origin s 0x3335) (rd : DataReadable s (gpr s 5 + (-96#64)) 4) :
    ∃ t, CertCursor atomCode origin t 0x3338 ∧
      gpr t = setReg (gpr s) 2 ((memLoad s.external (gpr s 5 + (-96#64)) 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3338
    (mov_r32_m32_low_effect_step_data 0x100003335 2 (.base 5 (.d8 0xa0)) (by decide) (by decide) (by decide))
    (mov_r32_m32_low_effect_exact_data 0x100003335 2 (.base 5 (.d8 0xa0)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem x3338 (h : CertCursor atomCode origin s 0x3338) :
    ∃ t, CertCursor atomCode origin t 0x333a ∧
      gpr t = setReg (gpr s) 6 ((dword s 0).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x333a
    (mov_r32_r32_effect_step 0x100003338 0xc6 (by decide))
    (mov_r32_r32_effect_exact 0x100003338 0xc6 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem x333a (h : CertCursor atomCode origin s 0x333a) :
    ∃ t, CertCursor atomCode origin t 0x333c ∧
      gpr t = setReg (gpr s) 6 ((dword s 6 - dword s 2).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x333c
    (sub_r32_r32_effect_step 0x10000333a 0xd6 (by decide))
    (sub_r32_r32_effect_exact 0x10000333a 0xd6 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.flags,.rip]; simp; exact ne) rfl

theorem x333c [DataModel σ] (h : CertCursor atomCode origin s 0x333c) (rd : DataReadable s (gpr s 5 + (-48#64)) 8) :
    ∃ t, CertCursor atomCode origin t 0x3340 ∧
      gpr t = setReg (gpr s) 2 (memLoad s.external (gpr s 5 + (-48#64)) 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3340
    (mov_r64_m64_effect_step_data 0x10000333c 0x48 (by decide) 2 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x10000333c 0x48 (by decide) 2 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem x3340 (h : CertCursor atomCode origin s 0x3340) :
    ∃ t, CertCursor atomCode origin t 0x3344 ∧
      gpr t = setReg (gpr s) 15 ((gpr s 2 + (gpr s 2 <<< (2 : Nat)) + 0)) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3344
    (lea_r64_effect_step 0x100003340 0x4c (by decide) 7 (.sib 2 (some 2) 2 .none) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100003340 0x4c (by decide) 7 (.sib 2 (some 2) 2 .none) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 15) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 15,.rip]; simp; exact ne) rfl

theorem x3344 [DataModel σ] (h : Binary.Site atomCode s 0x3344)
    (w : DataWritable s (gpr s 10 + (gpr s 15 <<< (2 : Nat)) + 0xc) 4) :
    ∃ t, Checked.PutBlock s t 0x3349 (gpr s 10 + (gpr s 15 <<< (2 : Nat)) + 0xc) (dword s 6) := by
  refine Checked.putBlock (n := 32) h 0x3349 w (dword s 6)
    (mov_m32_r32_effect_step_data 0x100003344 0x43 (by decide) 6 (.sib 10 (some 15) 2 (.d8 0xc)) (by decide) (by decide) (by decide))
    (mov_m32_r32_effect_exact_data 0x100003344 0x43 (by decide) 6 (.sib 10 (some 15) 2 (.d8 0xc)) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM32R32Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM32R32Effect]) rfl)

theorem x3349 (h : CertCursor atomCode origin s 0x3349) :
    ∃ t, CertCursor atomCode origin t 0x334c ∧
      gpr t = gpr s ∧
      cond t 4 = (gpr s 0 == gpr s 9) := by
  obtain ⟨t,go,e⟩ := certExec h 0x334c
    (cmp_r64_r64_effect_step 0x100003349 0x4c 0xc8 (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x100003349 0x4c 0xc8 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (gpr s 0) (gpr s 9) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF]

theorem x334c [DataModel σ] (h : CertCursor atomCode origin s 0x334c) :
    ∃ t, CertCursor atomCode origin t (if cond s 4 then 0x3fa6 else 0x3352) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 4 then 0x3fa6 else 0x3352)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000334c)
      (jcc_rel32_effect_step 0x10000334c 4 0xc54) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000334c)
      (jcc_rel32_effect_exact 0x10000334c 4 0xc54) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x3fa6 else pcAt 0x3352) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x3352 [DataModel σ] (h : CertCursor atomCode origin s 0x3352) (rd : DataReadable s (gpr s 5 + (-48#64)) 8) :
    ∃ t, CertCursor atomCode origin t 0x3356 ∧
      gpr t = setReg (gpr s) 2 (memLoad s.external (gpr s 5 + (-48#64)) 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3356
    (mov_r64_m64_effect_step_data 0x100003352 0x48 (by decide) 2 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x100003352 0x48 (by decide) 2 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem x3356 (h : CertCursor atomCode origin s 0x3356) :
    ∃ t, CertCursor atomCode origin t 0x3359 ∧
      gpr t = setReg (gpr s) 2 (gpr s 2 + 1) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3359
    (inc_r64_effect_step 0x100003356 0x48 0xc2 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x100003356 0x48 0xc2 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.flags,.rip]; simp; exact ne) rfl

theorem x3359 [DataModel σ] (h : Binary.Site atomCode s 0x3359)
    (w : DataWritable s (gpr s 5 + (-64#64)) 8) :
    ∃ t, Checked.PutBlock s t 0x335d (gpr s 5 + (-64#64)) (gpr s 2) := by
  refine Checked.putBlock (n := 64) h 0x335d w (gpr s 2)
    (mov_m64_r64_effect_step_data 0x100003359 0x48 (by decide) 2 (.base 5 (.d8 0xc0)) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x100003359 0x48 (by decide) 2 (.base 5 (.d8 0xc0)) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM64R64Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM64R64Effect]) rfl)

theorem x335d [DataModel σ] (h : CertCursor atomCode origin s 0x335d) (rd : DataReadable s (gpr s 0 + 0) 1) :
    ∃ t, CertCursor atomCode origin t 0x3360 ∧
      gpr t = setReg (gpr s) 6 (mergeGPR 8 (memLoad s.external (gpr s 0 + 0) 8) (gpr s 6)) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3360
    (mov_r8_m8_rex_effect_step_data 0x10000335d 0x40 (by decide) 6 (.base 0 .none) (by decide) (by decide) (by decide))
    (mov_r8_m8_rex_effect_exact_data 0x10000335d 0x40 (by decide) 6 (.base 0 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem x3360 (h : CertCursor atomCode origin s 0x3360) :
    ∃ t, CertCursor atomCode origin t 0x3364 ∧
      gpr t = setReg (gpr s) 7 (((octet s 6).setWidth 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3364
    (movzx_r32_r8_rex_effect_step 0x100003360 0x40 (by decide) 0xfe (by decide))
    (movzx_r32_r8_rex_effect_exact 0x100003360 0x40 (by decide) 0xfe (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem x3364 (h : CertCursor atomCode origin s 0x3364) :
    ∃ t, CertCursor atomCode origin t 0x3366 ∧
      gpr t = setReg (gpr s) 2 ((dword s 2 ^^^ dword s 2).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3366
    (xor_r32_r32_effect_step 0x100003364 0xd2 (by decide))
    (xor_r32_r32_effect_exact 0x100003364 0xd2 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.flags,.rip]; simp; exact ne) rfl

theorem x3366 (h : CertCursor atomCode origin s 0x3366) :
    ∃ t, CertCursor atomCode origin t 0x3369 ∧
      gpr t = gpr s ∧
      cond t 14 = condHolds 14 (cmpSpec (dword s 7) ((0x65 : BitVec 32))) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3369
    (cmp_r32_imm8_effect_step 0x100003366 0xff 0x65 (by decide) (by decide))
    (cmp_r32_imm8_effect_exact 0x100003366 0xff 0x65 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 7) ((0x65 : BitVec 32)) := sameFlags e.flags
    rw [CoreTransfer.cond,f]

theorem x3369 [DataModel σ] (h : CertCursor atomCode origin s 0x3369) :
    ∃ t, CertCursor atomCode origin t (if cond s 14 then 0x337f else 0x336b) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 14 then 0x337f else 0x336b)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100003369)
      (jcc_rel8_effect_step 0x100003369 14 0x14) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100003369)
      (jcc_rel8_effect_exact 0x100003369 14 0x14) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 14 then pcAt 0x337f else pcAt 0x336b) = _; cases cond s 14 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x336b (h : CertCursor atomCode origin s 0x336b) :
    ∃ t, CertCursor atomCode origin t 0x336e ∧
      gpr t = gpr s ∧
      cond t 15 = condHolds 15 (cmpSpec (dword s 7) ((0x73 : BitVec 32))) := by
  obtain ⟨t,go,e⟩ := certExec h 0x336e
    (cmp_r32_imm8_effect_step 0x10000336b 0xff 0x73 (by decide) (by decide))
    (cmp_r32_imm8_effect_exact 0x10000336b 0xff 0x73 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 7) ((0x73 : BitVec 32)) := sameFlags e.flags
    rw [CoreTransfer.cond,f]

theorem x336e [DataModel σ] (h : CertCursor atomCode origin s 0x336e) :
    ∃ t, CertCursor atomCode origin t (if cond s 15 then 0x33ab else 0x3370) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 15 then 0x33ab else 0x3370)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000336e)
      (jcc_rel8_effect_step 0x10000336e 15 0x3b) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000336e)
      (jcc_rel8_effect_exact 0x10000336e 15 0x3b) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 15 then pcAt 0x33ab else pcAt 0x3370) = _; cases cond s 15 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x3370 (h : CertCursor atomCode origin s 0x3370) :
    ∃ t, CertCursor atomCode origin t 0x3373 ∧
      gpr t = gpr s ∧
      cond t 4 = (dword s 7 == (0x66 : BitVec 32)) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3373
    (cmp_r32_imm8_effect_step 0x100003370 0xff 0x66 (by decide) (by decide))
    (cmp_r32_imm8_effect_exact 0x100003370 0xff 0x66 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 7) ((0x66 : BitVec 32)) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF]

theorem x3373 [DataModel σ] (h : CertCursor atomCode origin s 0x3373) :
    ∃ t, CertCursor atomCode origin t (if cond s 4 then 0x33ca else 0x3375) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 4 then 0x33ca else 0x3375)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100003373)
      (jcc_rel8_effect_step 0x100003373 4 0x55) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100003373)
      (jcc_rel8_effect_exact 0x100003373 4 0x55) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x33ca else pcAt 0x3375) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x3375 (h : CertCursor atomCode origin s 0x3375) :
    ∃ t, CertCursor atomCode origin t 0x3378 ∧
      gpr t = gpr s ∧
      cond t 4 = (dword s 7 == (0x6e : BitVec 32)) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3378
    (cmp_r32_imm8_effect_step 0x100003375 0xff 0x6e (by decide) (by decide))
    (cmp_r32_imm8_effect_exact 0x100003375 0xff 0x6e (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 7) ((0x6e : BitVec 32)) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF]

theorem x3378 [DataModel σ] (h : CertCursor atomCode origin s 0x3378) :
    ∃ t, CertCursor atomCode origin t (if cond s 4 then 0x33ca else 0x337a) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 4 then 0x33ca else 0x337a)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100003378)
      (jcc_rel8_effect_step 0x100003378 4 0x50) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100003378)
      (jcc_rel8_effect_exact 0x100003378 4 0x50) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x33ca else pcAt 0x337a) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x337a [DataModel σ] [StackModel σ] (h : CertCursor atomCode origin s 0x337a) :
    ∃ t, CertCursor atomCode origin t 0x3494 ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h 0x3494
    (jmp_rel32_effect_step_data 0x10000337a 0x115 (Nat.lt_of_lt_of_le (by decide) h.wide))
    (jmp_rel32_effect_exact_data 0x10000337a 0x115 (Nat.lt_of_lt_of_le (by decide) h.wide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x337f (h : CertCursor atomCode origin s 0x337f) :
    ∃ t, CertCursor atomCode origin t 0x3382 ∧
      gpr t = gpr s ∧
      cond t 4 = (dword s 7 == (0x22 : BitVec 32)) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3382
    (cmp_r32_imm8_effect_step 0x10000337f 0xff 0x22 (by decide) (by decide))
    (cmp_r32_imm8_effect_exact 0x10000337f 0xff 0x22 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 7) ((0x22 : BitVec 32)) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF]

theorem x3382 [DataModel σ] (h : CertCursor atomCode origin s 0x3382) :
    ∃ t, CertCursor atomCode origin t (if cond s 4 then 0x3444 else 0x3388) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 4 then 0x3444 else 0x3388)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100003382)
      (jcc_rel32_effect_step 0x100003382 4 0xbc) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100003382)
      (jcc_rel32_effect_exact 0x100003382 4 0xbc) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x3444 else pcAt 0x3388) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x3388 (h : CertCursor atomCode origin s 0x3388) :
    ∃ t, CertCursor atomCode origin t 0x338b ∧
      gpr t = gpr s ∧
      cond t 4 = (dword s 7 == (0x2d : BitVec 32)) := by
  obtain ⟨t,go,e⟩ := certExec h 0x338b
    (cmp_r32_imm8_effect_step 0x100003388 0xff 0x2d (by decide) (by decide))
    (cmp_r32_imm8_effect_exact 0x100003388 0xff 0x2d (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 7) ((0x2d : BitVec 32)) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF]

theorem x338b [DataModel σ] (h : CertCursor atomCode origin s 0x338b) :
    ∃ t, CertCursor atomCode origin t (if cond s 4 then 0x348b else 0x3391) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 4 then 0x348b else 0x3391)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000338b)
      (jcc_rel32_effect_step 0x10000338b 4 0xfa) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000338b)
      (jcc_rel32_effect_exact 0x10000338b 4 0xfa) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x348b else pcAt 0x3391) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x3391 (h : CertCursor atomCode origin s 0x3391) :
    ∃ t, CertCursor atomCode origin t 0x3394 ∧
      gpr t = gpr s ∧
      cond t 5 = !(dword s 7 == (0x5b : BitVec 32)) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3394
    (cmp_r32_imm8_effect_step 0x100003391 0xff 0x5b (by decide) (by decide))
    (cmp_r32_imm8_effect_exact 0x100003391 0xff 0x5b (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 7) ((0x5b : BitVec 32)) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

theorem x3394 [DataModel σ] (h : CertCursor atomCode origin s 0x3394) :
    ∃ t, CertCursor atomCode origin t (if cond s 5 then 0x3494 else 0x339a) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 5 then 0x3494 else 0x339a)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100003394)
      (jcc_rel32_effect_step 0x100003394 5 0xfa) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100003394)
      (jcc_rel32_effect_exact 0x100003394 5 0xfa) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0x3494 else pcAt 0x339a) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x339a (h : CertCursor atomCode origin s 0x339a) :
    ∃ t, CertCursor atomCode origin t 0x339d ∧
      gpr t = setReg (gpr s) 0 (gpr s 0 + 1) := by
  obtain ⟨t,go,e⟩ := certExec h 0x339d
    (inc_r64_effect_step 0x10000339a 0x48 0xc0 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x10000339a 0x48 0xc0 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem x339d [DataModel σ] (h : Binary.Site atomCode s 0x339d)
    (w : DataWritable s (gpr s 5 + (-88#64)) 8) :
    ∃ t, Checked.PutBlock s t 0x33a1 (gpr s 5 + (-88#64)) (gpr s 0) := by
  refine Checked.putBlock (n := 64) h 0x33a1 w (gpr s 0)
    (mov_m64_r64_effect_step_data 0x10000339d 0x48 (by decide) 0 (.base 5 (.d8 0xa8)) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x10000339d 0x48 (by decide) 0 (.base 5 (.d8 0xa8)) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM64R64Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM64R64Effect]) rfl)

theorem x33a1 (h : CertCursor atomCode origin s 0x33a1) :
    ∃ t, CertCursor atomCode origin t 0x33a6 ∧
      gpr t = setReg (gpr s) 7 (((0x2 : BitVec 32)).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x33a6
    (mov_r32_imm32_effect_step 0x1000033a1 0xbf (by decide) 0x2)
    (mov_r32_imm32_effect_exact 0x1000033a1 0xbf (by decide) 0x2)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem x33a6 [DataModel σ] [StackModel σ] (h : CertCursor atomCode origin s 0x33a6) :
    ∃ t, CertCursor atomCode origin t 0x3602 ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h 0x3602
    (jmp_rel32_effect_step_data 0x1000033a6 0x257 (Nat.lt_of_lt_of_le (by decide) h.wide))
    (jmp_rel32_effect_exact_data 0x1000033a6 0x257 (Nat.lt_of_lt_of_le (by decide) h.wide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x33ab (h : CertCursor atomCode origin s 0x33ab) :
    ∃ t, CertCursor atomCode origin t 0x33ae ∧
      gpr t = gpr s ∧
      cond t 4 = (dword s 7 == (0x74 : BitVec 32)) := by
  obtain ⟨t,go,e⟩ := certExec h 0x33ae
    (cmp_r32_imm8_effect_step 0x1000033ab 0xff 0x74 (by decide) (by decide))
    (cmp_r32_imm8_effect_exact 0x1000033ab 0xff 0x74 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 7) ((0x74 : BitVec 32)) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF]

theorem x33ae [DataModel σ] (h : CertCursor atomCode origin s 0x33ae) :
    ∃ t, CertCursor atomCode origin t (if cond s 4 then 0x33ca else 0x33b0) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 4 then 0x33ca else 0x33b0)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000033ae)
      (jcc_rel8_effect_step 0x1000033ae 4 0x1a) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000033ae)
      (jcc_rel8_effect_exact 0x1000033ae 4 0x1a) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x33ca else pcAt 0x33b0) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x33b0 (h : CertCursor atomCode origin s 0x33b0) :
    ∃ t, CertCursor atomCode origin t 0x33b3 ∧
      gpr t = gpr s ∧
      cond t 5 = !(dword s 7 == (0x7b : BitVec 32)) := by
  obtain ⟨t,go,e⟩ := certExec h 0x33b3
    (cmp_r32_imm8_effect_step 0x1000033b0 0xff 0x7b (by decide) (by decide))
    (cmp_r32_imm8_effect_exact 0x1000033b0 0xff 0x7b (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 7) ((0x7b : BitVec 32)) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

theorem x33b3 [DataModel σ] (h : CertCursor atomCode origin s 0x33b3) :
    ∃ t, CertCursor atomCode origin t (if cond s 5 then 0x3494 else 0x33b9) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 5 then 0x3494 else 0x33b9)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000033b3)
      (jcc_rel32_effect_step 0x1000033b3 5 0xdb) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000033b3)
      (jcc_rel32_effect_exact 0x1000033b3 5 0xdb) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0x3494 else pcAt 0x33b9) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x33b9 (h : CertCursor atomCode origin s 0x33b9) :
    ∃ t, CertCursor atomCode origin t 0x33bc ∧
      gpr t = setReg (gpr s) 0 (gpr s 0 + 1) := by
  obtain ⟨t,go,e⟩ := certExec h 0x33bc
    (inc_r64_effect_step 0x1000033b9 0x48 0xc0 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x1000033b9 0x48 0xc0 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem x33bc [DataModel σ] (h : Binary.Site atomCode s 0x33bc)
    (w : DataWritable s (gpr s 5 + (-88#64)) 8) :
    ∃ t, Checked.PutBlock s t 0x33c0 (gpr s 5 + (-88#64)) (gpr s 0) := by
  refine Checked.putBlock (n := 64) h 0x33c0 w (gpr s 0)
    (mov_m64_r64_effect_step_data 0x1000033bc 0x48 (by decide) 0 (.base 5 (.d8 0xa8)) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x1000033bc 0x48 (by decide) 0 (.base 5 (.d8 0xa8)) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM64R64Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM64R64Effect]) rfl)

theorem x33c0 (h : CertCursor atomCode origin s 0x33c0) :
    ∃ t, CertCursor atomCode origin t 0x33c5 ∧
      gpr t = setReg (gpr s) 7 (((0x1 : BitVec 32)).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x33c5
    (mov_r32_imm32_effect_step 0x1000033c0 0xbf (by decide) 0x1)
    (mov_r32_imm32_effect_exact 0x1000033c0 0xbf (by decide) 0x1)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem x33c5 [DataModel σ] [StackModel σ] (h : CertCursor atomCode origin s 0x33c5) :
    ∃ t, CertCursor atomCode origin t 0x3602 ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h 0x3602
    (jmp_rel32_effect_step_data 0x1000033c5 0x238 (Nat.lt_of_lt_of_le (by decide) h.wide))
    (jmp_rel32_effect_exact_data 0x1000033c5 0x238 (Nat.lt_of_lt_of_le (by decide) h.wide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked.AtomWalk
