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

theorem x3563 (h : CertCursor decimalCode origin s 0x3563) :
    ∃ t, CertCursor decimalCode origin t 0x3567 ∧
      gpr t = setReg (gpr s) 2 ((gpr s 0 + 0x1)) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3567
    (lea_r64_effect_step 0x100003563 0x48 (by decide) 2 (.base 0 (.d8 0x1)) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100003563 0x48 (by decide) 2 (.base 0 (.d8 0x1)) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem x3567 [DataModel σ] (h : Binary.Site decimalCode s 0x3567)
    (w : DataWritable s (gpr s 5 + (-88#64)) 8) :
    ∃ t, Checked.PutBlock s t 0x356b (gpr s 5 + (-88#64)) (gpr s 2) := by
  refine Checked.putBlock (n := 64) h 0x356b w (gpr s 2)
    (mov_m64_r64_effect_step_data 0x100003567 0x48 (by decide) 2 (.base 5 (.d8 0xa8)) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x100003567 0x48 (by decide) 2 (.base 5 (.d8 0xa8)) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM64R64Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM64R64Effect]) rfl)

theorem x356b (h : CertCursor decimalCode origin s 0x356b) :
    ∃ t, CertCursor decimalCode origin t 0x356e ∧
      gpr t = gpr s ∧
      cond t 4 = (gpr s 2 == gpr s 9) := by
  obtain ⟨t,go,e⟩ := certExec h 0x356e
    (cmp_r64_r64_effect_step 0x10000356b 0x4c 0xca (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x10000356b 0x4c 0xca (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (gpr s 2) (gpr s 9) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF]

theorem x356e [DataModel σ] (h : CertCursor decimalCode origin s 0x356e) :
    ∃ t, CertCursor decimalCode origin t (if cond s 4 then 0x35d6 else 0x3570) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 4 then 0x35d6 else 0x3570)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000356e)
      (jcc_rel8_effect_step 0x10000356e 4 0x66) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000356e)
      (jcc_rel8_effect_exact 0x10000356e 4 0x66) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x35d6 else pcAt 0x3570) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x3570 [DataModel σ] (h : CertCursor decimalCode origin s 0x3570) (rd : DataReadable s (gpr s 2 + 0) 1) :
    ∃ t, CertCursor decimalCode origin t 0x3573 ∧
      gpr t = setReg (gpr s) 6 (((memLoad s.external (gpr s 2 + 0) 8).setWidth 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3573
    (movzx_r32_m8_effect_step_data 0x100003570 6 (.base 2 .none) (by decide) (by decide) (by decide))
    (movzx_r32_m8_effect_exact_data 0x100003570 6 (.base 2 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem x3573 (h : CertCursor decimalCode origin s 0x3573) :
    ∃ t, CertCursor decimalCode origin t 0x3576 ∧
      gpr t = gpr s ∧
      cond t 4 = (dword s 6 == (0x2d : BitVec 32)) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3576
    (cmp_r32_imm8_effect_step 0x100003573 0xfe 0x2d (by decide) (by decide))
    (cmp_r32_imm8_effect_exact 0x100003573 0xfe 0x2d (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 6) ((0x2d : BitVec 32)) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF]

theorem x3576 [DataModel σ] (h : CertCursor decimalCode origin s 0x3576) :
    ∃ t, CertCursor decimalCode origin t (if cond s 4 then 0x357d else 0x3578) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 4 then 0x357d else 0x3578)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100003576)
      (jcc_rel8_effect_step 0x100003576 4 0x5) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100003576)
      (jcc_rel8_effect_exact 0x100003576 4 0x5) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x357d else pcAt 0x3578) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x3578 (h : CertCursor decimalCode origin s 0x3578) :
    ∃ t, CertCursor decimalCode origin t 0x357b ∧
      gpr t = gpr s ∧
      cond t 5 = !(dword s 6 == (0x2b : BitVec 32)) := by
  obtain ⟨t,go,e⟩ := certExec h 0x357b
    (cmp_r32_imm8_effect_step 0x100003578 0xfe 0x2b (by decide) (by decide))
    (cmp_r32_imm8_effect_exact 0x100003578 0xfe 0x2b (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 6) ((0x2b : BitVec 32)) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

theorem x357b [DataModel σ] (h : CertCursor decimalCode origin s 0x357b) :
    ∃ t, CertCursor decimalCode origin t (if cond s 5 then 0x3588 else 0x357d) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 5 then 0x3588 else 0x357d)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000357b)
      (jcc_rel8_effect_step 0x10000357b 5 0xb) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000357b)
      (jcc_rel8_effect_exact 0x10000357b 5 0xb) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0x3588 else pcAt 0x357d) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x357d (h : CertCursor decimalCode origin s 0x357d) :
    ∃ t, CertCursor decimalCode origin t 0x3581 ∧
      gpr t = setReg (gpr s) 0 (gpr s 0 + 0x2) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3581
    (add_r64_imm8_effect_step 0x10000357d 0x48 0xc0 0x2 (by decide) (by decide) (by decide))
    (add_r64_imm8_effect_exact 0x10000357d 0x48 0xc0 0x2 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem x3581 [DataModel σ] (h : Binary.Site decimalCode s 0x3581)
    (w : DataWritable s (gpr s 5 + (-88#64)) 8) :
    ∃ t, Checked.PutBlock s t 0x3585 (gpr s 5 + (-88#64)) (gpr s 0) := by
  refine Checked.putBlock (n := 64) h 0x3585 w (gpr s 0)
    (mov_m64_r64_effect_step_data 0x100003581 0x48 (by decide) 0 (.base 5 (.d8 0xa8)) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x100003581 0x48 (by decide) 0 (.base 5 (.d8 0xa8)) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM64R64Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM64R64Effect]) rfl)

theorem x3585 (h : CertCursor decimalCode origin s 0x3585) :
    ∃ t, CertCursor decimalCode origin t 0x3588 ∧
      gpr t = setReg (gpr s) 2 (gpr s 0) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3588
    (mov_r64_r64_effect_step 0x100003585 0x48 0xc2 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100003585 0x48 0xc2 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem x3588 (h : CertCursor decimalCode origin s 0x3588) :
    ∃ t, CertCursor decimalCode origin t 0x358b ∧
      gpr t = gpr s ∧
      cond t 3 = !decide ((gpr s 2).toNat < (gpr s 9).toNat) := by
  obtain ⟨t,go,e⟩ := certExec h 0x358b
    (cmp_r64_r64_effect_step 0x100003588 0x4c 0xca (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x100003588 0x4c 0xca (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (gpr s 2) (gpr s 9) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_3,f,Refine.cmpSpec_CF]

theorem x358b [DataModel σ] (h : CertCursor decimalCode origin s 0x358b) :
    ∃ t, CertCursor decimalCode origin t (if cond s 3 then 0x35ef else 0x358d) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 3 then 0x35ef else 0x358d)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000358b)
      (jcc_rel8_effect_step 0x10000358b 3 0x62) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000358b)
      (jcc_rel8_effect_exact 0x10000358b 3 0x62) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 3 then pcAt 0x35ef else pcAt 0x358d) = _; cases cond s 3 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x358d (h : CertCursor decimalCode origin s 0x358d) :
    ∃ t, CertCursor decimalCode origin t 0x3590 ∧
      gpr t = setReg (gpr s) 7 (gpr s 2) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3590
    (mov_r64_r64_effect_step 0x10000358d 0x48 0xd7 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x10000358d 0x48 0xd7 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem x3590 [DataModel σ] (h : CertCursor decimalCode origin s 0x3590) (rd : DataReadable s (gpr s 7 + 0) 1) :
    ∃ t, CertCursor decimalCode origin t 0x3593 ∧
      gpr t = setReg (gpr s) 6 (mergeGPR 8 (memLoad s.external (gpr s 7 + 0) 8) (gpr s 6)) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3593
    (mov_r8_m8_rex_effect_step_data 0x100003590 0x40 (by decide) 6 (.base 7 .none) (by decide) (by decide) (by decide))
    (mov_r8_m8_rex_effect_exact_data 0x100003590 0x40 (by decide) 6 (.base 7 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem x3593 (h : CertCursor decimalCode origin s 0x3593) :
    ∃ t, CertCursor decimalCode origin t 0x3597 ∧
      gpr t = setReg (gpr s) 6 (mergeGPR 8 (octet s 6 + 0xd0) (gpr s 6)) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3597
    (add_r8_imm8_rex_effect_step 0x100003593 0x40 0xc6 0xd0 (by decide) (by decide) (by decide))
    (add_r8_imm8_rex_effect_exact 0x100003593 0x40 0xc6 0xd0 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.flags,.rip]; simp; exact ne) rfl

theorem x3597 (h : CertCursor decimalCode origin s 0x3597) :
    ∃ t, CertCursor decimalCode origin t 0x359b ∧
      gpr t = gpr s ∧
      cond t 7 = !decide ((octet s 6).toNat ≤ ((0x9 : BitVec 8)).toNat) := by
  obtain ⟨t,go,e⟩ := certExec h 0x359b
    (cmp_r8_imm8_rex_effect_step 0x100003597 0x40 0xfe 0x9 (by decide) (by decide) (by decide))
    (cmp_r8_imm8_rex_effect_exact 0x100003597 0x40 0xfe 0x9 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (octet s 6) ((0x9 : BitVec 8)) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_7,f,Refine.cmpSpec_CF,cmpSpec_ZF,Refine.toNat_lt_or_beq]

theorem x359b [DataModel σ] (h : CertCursor decimalCode origin s 0x359b) :
    ∃ t, CertCursor decimalCode origin t (if cond s 7 then 0x35ac else 0x359d) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 7 then 0x35ac else 0x359d)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000359b)
      (jcc_rel8_effect_step 0x10000359b 7 0xf) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000359b)
      (jcc_rel8_effect_exact 0x10000359b 7 0xf) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 7 then pcAt 0x35ac else pcAt 0x359d) = _; cases cond s 7 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x359d (h : CertCursor decimalCode origin s 0x359d) :
    ∃ t, CertCursor decimalCode origin t 0x35a0 ∧
      gpr t = setReg (gpr s) 7 (gpr s 7 + 1) := by
  obtain ⟨t,go,e⟩ := certExec h 0x35a0
    (inc_r64_effect_step 0x10000359d 0x48 0xc7 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x10000359d 0x48 0xc7 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.flags,.rip]; simp; exact ne) rfl

theorem x35a0 [DataModel σ] (h : Binary.Site decimalCode s 0x35a0)
    (w : DataWritable s (gpr s 5 + (-88#64)) 8) :
    ∃ t, Checked.PutBlock s t 0x35a4 (gpr s 5 + (-88#64)) (gpr s 7) := by
  refine Checked.putBlock (n := 64) h 0x35a4 w (gpr s 7)
    (mov_m64_r64_effect_step_data 0x1000035a0 0x48 (by decide) 7 (.base 5 (.d8 0xa8)) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x1000035a0 0x48 (by decide) 7 (.base 5 (.d8 0xa8)) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM64R64Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM64R64Effect]) rfl)

theorem x35a4 (h : CertCursor decimalCode origin s 0x35a4) :
    ∃ t, CertCursor decimalCode origin t 0x35a7 ∧
      gpr t = gpr s ∧
      cond t 5 = !(gpr s 7 == gpr s 9) := by
  obtain ⟨t,go,e⟩ := certExec h 0x35a7
    (cmp_r64_r64_effect_step 0x1000035a4 0x4c 0xcf (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x1000035a4 0x4c 0xcf (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (gpr s 7) (gpr s 9) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

theorem x35a7 [DataModel σ] (h : CertCursor decimalCode origin s 0x35a7) :
    ∃ t, CertCursor decimalCode origin t (if cond s 5 then 0x3590 else 0x35a9) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 5 then 0x3590 else 0x35a9)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000035a7)
      (jcc_rel8_effect_step 0x1000035a7 5 0xe7) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000035a7)
      (jcc_rel8_effect_exact 0x1000035a7 5 0xe7) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0x3590 else pcAt 0x35a9) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x35a9 (h : CertCursor decimalCode origin s 0x35a9) :
    ∃ t, CertCursor decimalCode origin t 0x35ac ∧
      gpr t = setReg (gpr s) 7 (gpr s 9) := by
  obtain ⟨t,go,e⟩ := certExec h 0x35ac
    (mov_r64_r64_effect_step 0x1000035a9 0x4c 0xcf (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x1000035a9 0x4c 0xcf (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem x35ac (h : CertCursor decimalCode origin s 0x35ac) :
    ∃ t, CertCursor decimalCode origin t 0x35af ∧
      gpr t = setReg (gpr s) 6 (gpr s 2) := by
  obtain ⟨t,go,e⟩ := certExec h 0x35af
    (mov_r64_r64_effect_step 0x1000035ac 0x48 0xd6 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x1000035ac 0x48 0xd6 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem x35af (h : CertCursor decimalCode origin s 0x35af) :
    ∃ t, CertCursor decimalCode origin t 0x35b2 ∧
      gpr t = setReg (gpr s) 2 (gpr s 7) := by
  obtain ⟨t,go,e⟩ := certExec h 0x35b2
    (mov_r64_r64_effect_step 0x1000035af 0x48 0xfa (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x1000035af 0x48 0xfa (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem x35b2 [DataModel σ] [StackModel σ] (h : CertCursor decimalCode origin s 0x35b2) :
    ∃ t, CertCursor decimalCode origin t 0x35f2 ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h 0x35f2
    (jmp_rel8_effect_step_data 0x1000035b2 0x3e (Nat.lt_of_lt_of_le (by decide) h.wide))
    (jmp_rel8_effect_exact_data 0x1000035b2 0x3e (Nat.lt_of_lt_of_le (by decide) h.wide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x35b4 (h : CertCursor decimalCode origin s 0x35b4) :
    ∃ t, CertCursor decimalCode origin t 0x35b9 ∧
      gpr t = setReg (gpr s) 7 (((0x6 : BitVec 32)).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x35b9
    (mov_r32_imm32_effect_step 0x1000035b4 0xbf (by decide) 0x6)
    (mov_r32_imm32_effect_exact 0x1000035b4 0xbf (by decide) 0x6)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem x35b9 (h : CertCursor decimalCode origin s 0x35b9) :
    ∃ t, CertCursor decimalCode origin t 0x35bd ∧
      gpr t = gpr s ∧
      cond t 4 = (octet s 12 == (0x2e : BitVec 8)) := by
  obtain ⟨t,go,e⟩ := certExec h 0x35bd
    (cmp_r8_imm8_rex_effect_step 0x1000035b9 0x41 0xfc 0x2e (by decide) (by decide) (by decide))
    (cmp_r8_imm8_rex_effect_exact 0x1000035b9 0x41 0xfc 0x2e (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (octet s 12) ((0x2e : BitVec 8)) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF]

theorem x35bd [DataModel σ] (h : CertCursor decimalCode origin s 0x35bd) :
    ∃ t, CertCursor decimalCode origin t (if cond s 4 then 0x3602 else 0x35bf) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 4 then 0x3602 else 0x35bf)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000035bd)
      (jcc_rel8_effect_step 0x1000035bd 4 0x43) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000035bd)
      (jcc_rel8_effect_exact 0x1000035bd 4 0x43) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x3602 else pcAt 0x35bf) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x35bf (h : CertCursor decimalCode origin s 0x35bf) :
    ∃ t, CertCursor decimalCode origin t 0x35c5 ∧
      gpr t = gpr s ∧
      cond t 7 = !decide ((dword s 6).toNat ≤ ((0x10cc : BitVec 32)).toNat) := by
  obtain ⟨t,go,e⟩ := certExec h 0x35c5
    (cmp_r32_imm32_effect_step 0x1000035bf 0xfe 0x10cc (by decide) (by decide))
    (cmp_r32_imm32_effect_exact 0x1000035bf 0xfe 0x10cc (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 6) ((0x10cc : BitVec 32)) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_7,f,Refine.cmpSpec_CF,cmpSpec_ZF,Refine.toNat_lt_or_beq]

theorem x35c5 [DataModel σ] (h : CertCursor decimalCode origin s 0x35c5) :
    ∃ t, CertCursor decimalCode origin t (if cond s 7 then 0x3fa6 else 0x35cb) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 7 then 0x3fa6 else 0x35cb)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000035c5)
      (jcc_rel32_effect_step 0x1000035c5 7 0x9db) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000035c5)
      (jcc_rel32_effect_exact 0x1000035c5 7 0x9db) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 7 then pcAt 0x3fa6 else pcAt 0x35cb) = _; cases cond s 7 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x35cb (h : CertCursor decimalCode origin s 0x35cb) :
    ∃ t, CertCursor decimalCode origin t 0x35ce ∧
      gpr t = setReg (gpr s) 2 (mergeGPR 8 (octet s 2 &&& octet s 8) (gpr s 2)) := by
  obtain ⟨t,go,e⟩ := certExec h 0x35ce
    (and_r8_r8_rex_effect_step 0x1000035cb 0x44 0xc2 (by decide) (by decide))
    (and_r8_r8_rex_effect_exact 0x1000035cb 0x44 0xc2 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.flags,.rip]; simp; exact ne) rfl

theorem x35ce (h : CertCursor decimalCode origin s 0x35ce) :
    ∃ t, CertCursor decimalCode origin t 0x35d1 ∧
      gpr t = setReg (gpr s) 7 (((octet s 2).setWidth 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x35d1
    (movzx_r32_r8_effect_step 0x1000035ce 0xfa (by decide) (by decide))
    (movzx_r32_r8_effect_exact 0x1000035ce 0xfa (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem x35d1 (h : CertCursor decimalCode origin s 0x35d1) :
    ∃ t, CertCursor decimalCode origin t 0x35d4 ∧
      gpr t = setReg (gpr s) 7 ((dword s 7 + 0x5).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x35d4
    (add_r32_imm8_effect_step 0x1000035d1 0xc7 0x5 (by decide) (by decide))
    (add_r32_imm8_effect_exact 0x1000035d1 0xc7 0x5 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.flags,.rip]; simp; exact ne) rfl

theorem x35d4 [DataModel σ] [StackModel σ] (h : CertCursor decimalCode origin s 0x35d4) :
    ∃ t, CertCursor decimalCode origin t 0x3602 ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h 0x3602
    (jmp_rel8_effect_step_data 0x1000035d4 0x2c (Nat.lt_of_lt_of_le (by decide) h.wide))
    (jmp_rel8_effect_exact_data 0x1000035d4 0x2c (Nat.lt_of_lt_of_le (by decide) h.wide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x35d6 (h : CertCursor decimalCode origin s 0x35d6) :
    ∃ t, CertCursor decimalCode origin t 0x35d9 ∧
      gpr t = setReg (gpr s) 2 (gpr s 9) := by
  obtain ⟨t,go,e⟩ := certExec h 0x35d9
    (mov_r64_r64_effect_step 0x1000035d6 0x4c 0xca (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x1000035d6 0x4c 0xca (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem x35d9 (h : CertCursor decimalCode origin s 0x35d9) :
    ∃ t, CertCursor decimalCode origin t 0x35dc ∧
      gpr t = setReg (gpr s) 6 (gpr s 9) := by
  obtain ⟨t,go,e⟩ := certExec h 0x35dc
    (mov_r64_r64_effect_step 0x1000035d9 0x4c 0xce (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x1000035d9 0x4c 0xce (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem x35dc [DataModel σ] [StackModel σ] (h : CertCursor decimalCode origin s 0x35dc) :
    ∃ t, CertCursor decimalCode origin t 0x35f2 ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h 0x35f2
    (jmp_rel8_effect_step_data 0x1000035dc 0x14 (Nat.lt_of_lt_of_le (by decide) h.wide))
    (jmp_rel8_effect_exact_data 0x1000035dc 0x14 (Nat.lt_of_lt_of_le (by decide) h.wide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x35de [DataModel σ] (h : Binary.Site decimalCode s 0x35de)
    (w : DataWritable s (gpr s 10 + (gpr s 15 <<< (2 : Nat)) + 0) 4) :
    ∃ t, Checked.PutBlock s t 0x35e6 (gpr s 10 + (gpr s 15 <<< (2 : Nat)) + 0) (0x6#32) := by
  refine Checked.putBlock (n := 32) h 0x35e6 w (0x6#32)
    (mov_m32_imm32_rex_effect_step_data 0x1000035de 0x43 (by decide) (.sib 10 (some 15) 2 .none) (by decide) (by decide) (by decide) 0x6)
    (mov_m32_imm32_rex_effect_exact_data 0x1000035de 0x43 (by decide) (.sib 10 (some 15) 2 .none) (by decide) (by decide) (by decide) 0x6)
    ⟨h.rip,w⟩ rfl rfl (by rw [movM32Imm32Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM32Imm32Effect]) rfl)

theorem x35e6 (h : CertCursor decimalCode origin s 0x35e6) :
    ∃ t, CertCursor decimalCode origin t 0x35e9 ∧
      gpr t = setReg (gpr s) 0 (gpr s 9) := by
  obtain ⟨t,go,e⟩ := certExec h 0x35e9
    (mov_r64_r64_effect_step 0x1000035e6 0x4c 0xc8 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x1000035e6 0x4c 0xc8 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem x35e9 [DataModel σ] (h : CertCursor decimalCode origin s 0x35e9) (rd : DataReadable s (gpr s 5 + (-72#64)) 8) :
    ∃ t, CertCursor decimalCode origin t 0x35ed ∧
      gpr t = setReg (gpr s) 8 (memLoad s.external (gpr s 5 + (-72#64)) 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x35ed
    (mov_r64_m64_effect_step_data 0x1000035e9 0x4c (by decide) 0 (.base 5 (.d8 0xb8)) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x1000035e9 0x4c (by decide) 0 (.base 5 (.d8 0xb8)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 8) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 8,.rip]; simp; exact ne) rfl

theorem x35ed [DataModel σ] [StackModel σ] (h : CertCursor decimalCode origin s 0x35ed) :
    ∃ t, CertCursor decimalCode origin t 0x365c ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h 0x365c
    (jmp_rel8_effect_step_data 0x1000035ed 0x6d (Nat.lt_of_lt_of_le (by decide) h.wide))
    (jmp_rel8_effect_exact_data 0x1000035ed 0x6d (Nat.lt_of_lt_of_le (by decide) h.wide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x35ef (h : CertCursor decimalCode origin s 0x35ef) :
    ∃ t, CertCursor decimalCode origin t 0x35f2 ∧
      gpr t = setReg (gpr s) 6 (gpr s 2) := by
  obtain ⟨t,go,e⟩ := certExec h 0x35f2
    (mov_r64_r64_effect_step 0x1000035ef 0x48 0xd6 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x1000035ef 0x48 0xd6 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem x35f2 (h : CertCursor decimalCode origin s 0x35f2) :
    ∃ t, CertCursor decimalCode origin t 0x35f7 ∧
      gpr t = setReg (gpr s) 7 (((0x6 : BitVec 32)).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x35f7
    (mov_r32_imm32_effect_step 0x1000035f2 0xbf (by decide) 0x6)
    (mov_r32_imm32_effect_exact 0x1000035f2 0xbf (by decide) 0x6)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem x35f7 (h : CertCursor decimalCode origin s 0x35f7) :
    ∃ t, CertCursor decimalCode origin t 0x35fa ∧
      gpr t = setReg (gpr s) 0 (gpr s 2) := by
  obtain ⟨t,go,e⟩ := certExec h 0x35fa
    (mov_r64_r64_effect_step 0x1000035f7 0x48 0xd0 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x1000035f7 0x48 0xd0 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem x35fa (h : CertCursor decimalCode origin s 0x35fa) :
    ∃ t, CertCursor decimalCode origin t 0x35fc ∧
      gpr t = gpr s ∧
      cond t 4 = (dword s 2 == dword s 6) := by
  obtain ⟨t,go,e⟩ := certExec h 0x35fc
    (cmp_r32_r32_effect_step 0x1000035fa 0xf2 (by decide))
    (cmp_r32_r32_effect_exact 0x1000035fa 0xf2 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 2) (dword s 6) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF]

theorem x35fc [DataModel σ] (h : CertCursor decimalCode origin s 0x35fc) :
    ∃ t, CertCursor decimalCode origin t (if cond s 4 then 0x3fa6 else 0x3602) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 4 then 0x3fa6 else 0x3602)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000035fc)
      (jcc_rel32_effect_step 0x1000035fc 4 0x9a4) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000035fc)
      (jcc_rel32_effect_exact 0x1000035fc 4 0x9a4) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x3fa6 else pcAt 0x3602) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked.Numeric
