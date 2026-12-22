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

theorem x348b (h : CertCursor decimalCode origin s 0x348b) :
    ∃ t, CertCursor decimalCode origin t 0x348e ∧
      gpr t = setReg (gpr s) 0 (gpr s 0 + 1) := by
  obtain ⟨t,go,e⟩ := certExec h 0x348e
    (inc_r64_effect_step 0x10000348b 0x48 0xc0 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x10000348b 0x48 0xc0 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem x348e [DataModel σ] (h : Binary.Site decimalCode s 0x348e)
    (w : DataWritable s (gpr s 5 + (-88#64)) 8) :
    ∃ t, Checked.PutBlock s t 0x3492 (gpr s 5 + (-88#64)) (gpr s 0) := by
  refine Checked.putBlock (n := 64) h 0x3492 w (gpr s 0)
    (mov_m64_r64_effect_step_data 0x10000348e 0x48 (by decide) 0 (.base 5 (.d8 0xa8)) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x10000348e 0x48 (by decide) 0 (.base 5 (.d8 0xa8)) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM64R64Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM64R64Effect]) rfl)

theorem x3492 (h : CertCursor decimalCode origin s 0x3492) :
    ∃ t, CertCursor decimalCode origin t 0x3494 ∧
      gpr t = setReg (gpr s) 2 (mergeGPR 8 (0x1) (gpr s 2)) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3494
    (mov_r8_imm8_effect_step 0x100003492 0xb2 (by decide) 0x1)
    (mov_r8_imm8_effect_exact 0x100003492 0xb2 (by decide) 0x1)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem x3494 (h : CertCursor decimalCode origin s 0x3494) :
    ∃ t, CertCursor decimalCode origin t 0x3497 ∧
      gpr t = gpr s ∧
      cond t 4 = (gpr s 0 == gpr s 9) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3497
    (cmp_r64_r64_effect_step 0x100003494 0x4c 0xc8 (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x100003494 0x4c 0xc8 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (gpr s 0) (gpr s 9) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF]

theorem x3497 [DataModel σ] (h : CertCursor decimalCode origin s 0x3497) :
    ∃ t, CertCursor decimalCode origin t (if cond s 4 then 0x34b2 else 0x3499) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 4 then 0x34b2 else 0x3499)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100003497)
      (jcc_rel8_effect_step 0x100003497 4 0x19) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100003497)
      (jcc_rel8_effect_exact 0x100003497 4 0x19) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x34b2 else pcAt 0x3499) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x3499 [DataModel σ] (h : CertCursor decimalCode origin s 0x3499) (rd : DataReadable s (gpr s 0 + 0) 1) :
    ∃ t, CertCursor decimalCode origin t 0x349c ∧
      gpr t = gpr s ∧
      cond t 5 = !(memLoad s.external (gpr s 0 + 0) 8 == (0x30 : BitVec 8)) := by
  obtain ⟨t,go,e⟩ := certExec h 0x349c
    (cmp_m8_imm8_effect_step_data 0x100003499 (.base 0 .none) (by decide) (by decide) (by decide) 0x30)
    (cmp_m8_imm8_effect_exact_data 0x100003499 (.base 0 .none) (by decide) (by decide) (by decide) 0x30)
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (memLoad s.external (gpr s 0 + 0) 8) ((0x30 : BitVec 8)) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

theorem x349c [DataModel σ] (h : CertCursor decimalCode origin s 0x349c) :
    ∃ t, CertCursor decimalCode origin t (if cond s 5 then 0x34b2 else 0x349e) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 5 then 0x34b2 else 0x349e)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000349c)
      (jcc_rel8_effect_step 0x10000349c 5 0x14) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000349c)
      (jcc_rel8_effect_exact 0x10000349c 5 0x14) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0x34b2 else pcAt 0x349e) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x349e (h : CertCursor decimalCode origin s 0x349e) :
    ∃ t, CertCursor decimalCode origin t 0x34a1 ∧
      gpr t = setReg (gpr s) 0 (gpr s 0 + 1) := by
  obtain ⟨t,go,e⟩ := certExec h 0x34a1
    (inc_r64_effect_step 0x10000349e 0x48 0xc0 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x10000349e 0x48 0xc0 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem x34a1 [DataModel σ] (h : Binary.Site decimalCode s 0x34a1)
    (w : DataWritable s (gpr s 5 + (-88#64)) 8) :
    ∃ t, Checked.PutBlock s t 0x34a5 (gpr s 5 + (-88#64)) (gpr s 0) := by
  refine Checked.putBlock (n := 64) h 0x34a5 w (gpr s 0)
    (mov_m64_r64_effect_step_data 0x1000034a1 0x48 (by decide) 0 (.base 5 (.d8 0xa8)) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x1000034a1 0x48 (by decide) 0 (.base 5 (.d8 0xa8)) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM64R64Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM64R64Effect]) rfl)

theorem x34a5 (h : CertCursor decimalCode origin s 0x34a5) :
    ∃ t, CertCursor decimalCode origin t 0x34aa ∧
      gpr t = setReg (gpr s) 6 (((0x1 : BitVec 32)).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x34aa
    (mov_r32_imm32_effect_step 0x1000034a5 0xbe (by decide) 0x1)
    (mov_r32_imm32_effect_exact 0x1000034a5 0xbe (by decide) 0x1)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem x34aa (h : CertCursor decimalCode origin s 0x34aa) :
    ∃ t, CertCursor decimalCode origin t 0x34ad ∧
      gpr t = setReg (gpr s) 8 ((dword s 8 ^^^ dword s 8).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x34ad
    (xor_r32_r32_rex_effect_step 0x1000034aa 0x45 0xc0 (by decide) (by decide))
    (xor_r32_r32_rex_effect_exact 0x1000034aa 0x45 0xc0 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 8) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 8,.flags,.rip]; simp; exact ne) rfl

theorem x34ad (h : CertCursor decimalCode origin s 0x34ad) :
    ∃ t, CertCursor decimalCode origin t 0x34b0 ∧
      gpr t = setReg (gpr s) 7 (gpr s 0) := by
  obtain ⟨t,go,e⟩ := certExec h 0x34b0
    (mov_r64_r64_effect_step 0x1000034ad 0x48 0xc7 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x1000034ad 0x48 0xc7 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem x34b0 [DataModel σ] [StackModel σ] (h : CertCursor decimalCode origin s 0x34b0) :
    ∃ t, CertCursor decimalCode origin t 0x34ea ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h 0x34ea
    (jmp_rel8_effect_step_data 0x1000034b0 0x38 (Nat.lt_of_lt_of_le (by decide) h.wide))
    (jmp_rel8_effect_exact_data 0x1000034b0 0x38 (Nat.lt_of_lt_of_le (by decide) h.wide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x34b2 (h : CertCursor decimalCode origin s 0x34b2) :
    ∃ t, CertCursor decimalCode origin t 0x34b5 ∧
      gpr t = setReg (gpr s) 7 (gpr s 0) := by
  obtain ⟨t,go,e⟩ := certExec h 0x34b5
    (mov_r64_r64_effect_step 0x1000034b2 0x48 0xc7 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x1000034b2 0x48 0xc7 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem x34b5 (h : CertCursor decimalCode origin s 0x34b5) :
    ∃ t, CertCursor decimalCode origin t 0x34b8 ∧
      gpr t = setReg (gpr s) 6 (gpr s 0) := by
  obtain ⟨t,go,e⟩ := certExec h 0x34b8
    (mov_r64_r64_effect_step 0x1000034b5 0x48 0xc6 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x1000034b5 0x48 0xc6 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem x34b8 (h : CertCursor decimalCode origin s 0x34b8) :
    ∃ t, CertCursor decimalCode origin t 0x34bb ∧
      gpr t = gpr s ∧
      cond t 3 = !decide ((gpr s 0).toNat < (gpr s 9).toNat) := by
  obtain ⟨t,go,e⟩ := certExec h 0x34bb
    (cmp_r64_r64_effect_step 0x1000034b8 0x4c 0xc8 (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x1000034b8 0x4c 0xc8 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (gpr s 0) (gpr s 9) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_3,f,Refine.cmpSpec_CF]

theorem x34bb [DataModel σ] (h : CertCursor decimalCode origin s 0x34bb) :
    ∃ t, CertCursor decimalCode origin t (if cond s 3 then 0x34df else 0x34bd) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 3 then 0x34df else 0x34bd)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000034bb)
      (jcc_rel8_effect_step 0x1000034bb 3 0x22) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000034bb)
      (jcc_rel8_effect_exact 0x1000034bb 3 0x22) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 3 then pcAt 0x34df else pcAt 0x34bd) = _; cases cond s 3 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x34bd (h : CertCursor decimalCode origin s 0x34bd) :
    ∃ t, CertCursor decimalCode origin t 0x34c0 ∧
      gpr t = setReg (gpr s) 7 (gpr s 0) := by
  obtain ⟨t,go,e⟩ := certExec h 0x34c0
    (mov_r64_r64_effect_step 0x1000034bd 0x48 0xc7 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x1000034bd 0x48 0xc7 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem x34c0 [DataModel σ] (h : CertCursor decimalCode origin s 0x34c0) (rd : DataReadable s (gpr s 7 + 0) 1) :
    ∃ t, CertCursor decimalCode origin t 0x34c3 ∧
      gpr t = setReg (gpr s) 6 (mergeGPR 8 (memLoad s.external (gpr s 7 + 0) 8) (gpr s 6)) := by
  obtain ⟨t,go,e⟩ := certExec h 0x34c3
    (mov_r8_m8_rex_effect_step_data 0x1000034c0 0x40 (by decide) 6 (.base 7 .none) (by decide) (by decide) (by decide))
    (mov_r8_m8_rex_effect_exact_data 0x1000034c0 0x40 (by decide) 6 (.base 7 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem x34c3 (h : CertCursor decimalCode origin s 0x34c3) :
    ∃ t, CertCursor decimalCode origin t 0x34c7 ∧
      gpr t = setReg (gpr s) 6 (mergeGPR 8 (octet s 6 + 0xd0) (gpr s 6)) := by
  obtain ⟨t,go,e⟩ := certExec h 0x34c7
    (add_r8_imm8_rex_effect_step 0x1000034c3 0x40 0xc6 0xd0 (by decide) (by decide) (by decide))
    (add_r8_imm8_rex_effect_exact 0x1000034c3 0x40 0xc6 0xd0 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.flags,.rip]; simp; exact ne) rfl

theorem x34c7 (h : CertCursor decimalCode origin s 0x34c7) :
    ∃ t, CertCursor decimalCode origin t 0x34cb ∧
      gpr t = gpr s ∧
      cond t 7 = !decide ((octet s 6).toNat ≤ ((0x9 : BitVec 8)).toNat) := by
  obtain ⟨t,go,e⟩ := certExec h 0x34cb
    (cmp_r8_imm8_rex_effect_step 0x1000034c7 0x40 0xfe 0x9 (by decide) (by decide) (by decide))
    (cmp_r8_imm8_rex_effect_exact 0x1000034c7 0x40 0xfe 0x9 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (octet s 6) ((0x9 : BitVec 8)) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_7,f,Refine.cmpSpec_CF,cmpSpec_ZF,Refine.toNat_lt_or_beq]

theorem x34cb [DataModel σ] (h : CertCursor decimalCode origin s 0x34cb) :
    ∃ t, CertCursor decimalCode origin t (if cond s 7 then 0x34dc else 0x34cd) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 7 then 0x34dc else 0x34cd)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000034cb)
      (jcc_rel8_effect_step 0x1000034cb 7 0xf) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000034cb)
      (jcc_rel8_effect_exact 0x1000034cb 7 0xf) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 7 then pcAt 0x34dc else pcAt 0x34cd) = _; cases cond s 7 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x34cd (h : CertCursor decimalCode origin s 0x34cd) :
    ∃ t, CertCursor decimalCode origin t 0x34d0 ∧
      gpr t = setReg (gpr s) 7 (gpr s 7 + 1) := by
  obtain ⟨t,go,e⟩ := certExec h 0x34d0
    (inc_r64_effect_step 0x1000034cd 0x48 0xc7 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x1000034cd 0x48 0xc7 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.flags,.rip]; simp; exact ne) rfl

theorem x34d0 [DataModel σ] (h : Binary.Site decimalCode s 0x34d0)
    (w : DataWritable s (gpr s 5 + (-88#64)) 8) :
    ∃ t, Checked.PutBlock s t 0x34d4 (gpr s 5 + (-88#64)) (gpr s 7) := by
  refine Checked.putBlock (n := 64) h 0x34d4 w (gpr s 7)
    (mov_m64_r64_effect_step_data 0x1000034d0 0x48 (by decide) 7 (.base 5 (.d8 0xa8)) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x1000034d0 0x48 (by decide) 7 (.base 5 (.d8 0xa8)) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM64R64Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM64R64Effect]) rfl)

theorem x34d4 (h : CertCursor decimalCode origin s 0x34d4) :
    ∃ t, CertCursor decimalCode origin t 0x34d7 ∧
      gpr t = gpr s ∧
      cond t 5 = !(gpr s 7 == gpr s 9) := by
  obtain ⟨t,go,e⟩ := certExec h 0x34d7
    (cmp_r64_r64_effect_step 0x1000034d4 0x4c 0xcf (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x1000034d4 0x4c 0xcf (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (gpr s 7) (gpr s 9) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

theorem x34d7 [DataModel σ] (h : CertCursor decimalCode origin s 0x34d7) :
    ∃ t, CertCursor decimalCode origin t (if cond s 5 then 0x34c0 else 0x34d9) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 5 then 0x34c0 else 0x34d9)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000034d7)
      (jcc_rel8_effect_step 0x1000034d7 5 0xe7) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000034d7)
      (jcc_rel8_effect_exact 0x1000034d7 5 0xe7) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0x34c0 else pcAt 0x34d9) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x34d9 (h : CertCursor decimalCode origin s 0x34d9) :
    ∃ t, CertCursor decimalCode origin t 0x34dc ∧
      gpr t = setReg (gpr s) 7 (gpr s 9) := by
  obtain ⟨t,go,e⟩ := certExec h 0x34dc
    (mov_r64_r64_effect_step 0x1000034d9 0x4c 0xcf (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x1000034d9 0x4c 0xcf (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem x34dc (h : CertCursor decimalCode origin s 0x34dc) :
    ∃ t, CertCursor decimalCode origin t 0x34df ∧
      gpr t = setReg (gpr s) 6 (gpr s 7) := by
  obtain ⟨t,go,e⟩ := certExec h 0x34df
    (mov_r64_r64_effect_step 0x1000034dc 0x48 0xfe (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x1000034dc 0x48 0xfe (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem x34df (h : CertCursor decimalCode origin s 0x34df) :
    ∃ t, CertCursor decimalCode origin t 0x34e2 ∧
      gpr t = setReg (gpr s) 8 (mergeGPR 8 (0x1) (gpr s 8)) := by
  obtain ⟨t,go,e⟩ := certExec h 0x34e2
    (mov_r8_imm8_rex_effect_step 0x1000034df 0x41 (by decide) 0xb0 (by decide) 0x1)
    (mov_r8_imm8_rex_effect_exact 0x1000034df 0x41 (by decide) 0xb0 (by decide) 0x1)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 8) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 8,.rip]; simp; exact ne) rfl

theorem x34e2 (h : CertCursor decimalCode origin s 0x34e2) :
    ∃ t, CertCursor decimalCode origin t 0x34e4 ∧
      gpr t = setReg (gpr s) 6 ((dword s 6 - dword s 0).setWidth 64) ∧
      cond t 4 = ((dword s 6 - dword s 0) == 0) := by
  obtain ⟨t,go,e⟩ := certExec h 0x34e4
    (sub_r32_r32_effect_step 0x1000034e2 0xc6 (by decide))
    (sub_r32_r32_effect_exact 0x1000034e2 0xc6 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · refine written (t := t) (s := s) (d := 6) e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.flags,.rip]; simp; exact ne) rfl
  · have f : (CoreTransfer.status t).ZF =
        ((dword s 6 - dword s 0) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,f]

theorem x34e4 [DataModel σ] (h : CertCursor decimalCode origin s 0x34e4) :
    ∃ t, CertCursor decimalCode origin t (if cond s 4 then 0x3fa6 else 0x34ea) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 4 then 0x3fa6 else 0x34ea)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000034e4)
      (jcc_rel32_effect_step 0x1000034e4 4 0xabc) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000034e4)
      (jcc_rel32_effect_exact 0x1000034e4 4 0xabc) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x3fa6 else pcAt 0x34ea) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked.Numeric
