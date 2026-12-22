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

theorem x3602 [DataModel σ] (h : Binary.Site reduceCode s 0x3602)
    (w : DataWritable s (gpr s 10 + (gpr s 15 <<< (2 : Nat)) + 0) 4) :
    ∃ t, Checked.PutBlock s t 0x3606 (gpr s 10 + (gpr s 15 <<< (2 : Nat)) + 0) (dword s 7) := by
  refine Checked.putBlock (n := 32) h 0x3606 w (dword s 7)
    (mov_m32_r32_effect_step_data 0x100003602 0x43 (by decide) 7 (.sib 10 (some 15) 2 .none) (by decide) (by decide) (by decide))
    (mov_m32_r32_effect_exact_data 0x100003602 0x43 (by decide) 7 (.sib 10 (some 15) 2 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM32R32Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM32R32Effect]) rfl)

theorem x3606 (h : CertCursor reduceCode origin s 0x3606) :
    ∃ t, CertCursor reduceCode origin t 0x3609 ∧
      gpr t = gpr s ∧
      cond t 3 = !decide ((gpr s 0).toNat < (gpr s 9).toNat) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3609
    (cmp_r64_r64_effect_step 0x100003606 0x4c 0xc8 (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x100003606 0x4c 0xc8 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (gpr s 0) (gpr s 9) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_3,f,Refine.cmpSpec_CF]

theorem x3609 [DataModel σ] (h : CertCursor reduceCode origin s 0x3609) :
    ∃ t, CertCursor reduceCode origin t (if cond s 3 then 0x362a else 0x360b) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 3 then 0x362a else 0x360b)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100003609)
      (jcc_rel8_effect_step 0x100003609 3 0x1f) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100003609)
      (jcc_rel8_effect_exact 0x100003609 3 0x1f) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 3 then pcAt 0x362a else pcAt 0x360b) = _; cases cond s 3 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x362a (h : CertCursor reduceCode origin s 0x362a) :
    ∃ t, CertCursor reduceCode origin t 0x362d ∧
      gpr t = gpr s ∧
      cond t 7 = !decide ((dword s 7).toNat ≤ ((0x2 : BitVec 32)).toNat) := by
  obtain ⟨t,go,e⟩ := certExec h 0x362d
    (cmp_r32_imm8_effect_step 0x10000362a 0xff 0x2 (by decide) (by decide))
    (cmp_r32_imm8_effect_exact 0x10000362a 0xff 0x2 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 7) ((0x2 : BitVec 32)) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_7,f,Refine.cmpSpec_CF,cmpSpec_ZF,Refine.toNat_lt_or_beq]

theorem x362d [DataModel σ] (h : CertCursor reduceCode origin s 0x362d) (rd : DataReadable s (gpr s 5 + (-72#64)) 8) :
    ∃ t, CertCursor reduceCode origin t 0x3631 ∧
      gpr t = setReg (gpr s) 8 (memLoad s.external (gpr s 5 + (-72#64)) 64) ∧
      cond t 7 = cond s 7 := by
  obtain ⟨t,go,e⟩ := certExec h 0x3631
    (mov_r64_m64_effect_step_data 0x10000362d 0x4c (by decide) 0 (.base 5 (.d8 0xb8)) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x10000362d 0x4c (by decide) 0 (.base 5 (.d8 0xb8)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · refine written (t := t) (s := s) (d := 8) e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 8,.rip]; simp; exact ne) rfl
  · have f : CoreTransfer.status t = CoreTransfer.status s :=
      e.agrees.agree .flags (by change _ ∉ [Component.reg 8,.rip]; decide) rfl
    rw [CoreTransfer.cond,CoreTransfer.cond,f]

theorem x3631 [DataModel σ] (h : CertCursor reduceCode origin s 0x3631) :
    ∃ t, CertCursor reduceCode origin t (if cond s 7 then 0x365c else 0x3633) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 7 then 0x365c else 0x3633)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100003631)
      (jcc_rel8_effect_step 0x100003631 7 0x29) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100003631)
      (jcc_rel8_effect_exact 0x100003631 7 0x29) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 7 then pcAt 0x365c else pcAt 0x3633) = _; cases cond s 7 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x3633 (h : CertCursor reduceCode origin s 0x3633) :
    ∃ t, CertCursor reduceCode origin t 0x3636 ∧
      gpr t = gpr s ∧
      cond t 4 = (gpr s 0 == gpr s 9) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3636
    (cmp_r64_r64_effect_step 0x100003633 0x4c 0xc8 (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x100003633 0x4c 0xc8 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (gpr s 0) (gpr s 9) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF]

theorem x3636 [DataModel σ] (h : CertCursor reduceCode origin s 0x3636) :
    ∃ t, CertCursor reduceCode origin t (if cond s 4 then 0x370f else 0x363c) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 4 then 0x370f else 0x363c)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100003636)
      (jcc_rel32_effect_step 0x100003636 4 0xd3) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100003636)
      (jcc_rel32_effect_exact 0x100003636 4 0xd3) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x370f else pcAt 0x363c) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x363c (h : CertCursor reduceCode origin s 0x363c) :
    ∃ t, CertCursor reduceCode origin t 0x363e ∧
      gpr t = setReg (gpr s) 2 ((dword s 2 ^^^ dword s 2).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x363e
    (xor_r32_r32_effect_step 0x10000363c 0xd2 (by decide))
    (xor_r32_r32_effect_exact 0x10000363c 0xd2 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.flags,.rip]; simp; exact ne) rfl

theorem x363e (h : CertCursor reduceCode origin s 0x363e) :
    ∃ t, CertCursor reduceCode origin t 0x3641 ∧
      gpr t = gpr s ∧
      cond t 4 = (dword s 7 == (0x1 : BitVec 32)) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3641
    (cmp_r32_imm8_effect_step 0x10000363e 0xff 0x1 (by decide) (by decide))
    (cmp_r32_imm8_effect_exact 0x10000363e 0xff 0x1 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 7) ((0x1 : BitVec 32)) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF]

theorem x3641 (h : CertCursor reduceCode origin s 0x3641) :
    ∃ t, CertCursor reduceCode origin t 0x3644 ∧
      gpr t = setReg (gpr s) 2 (mergeGPR 8 (if cond s 4 then 1 else 0) (gpr s 2)) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3644
    (X86Proofs.Lift.StepEffect.atFlags fun c => (setcc_r8_effect_step 0x100003641 4 0xc2 (by decide) (by decide) c))
    (X86Proofs.Lift.StepExact.atFlags fun c => (setcc_r8_effect_exact 0x100003641 4 0xc2 (by decide) (by decide) c))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem x3644 (h : CertCursor reduceCode origin s 0x3644) :
    ∃ t, CertCursor reduceCode origin t 0x3647 ∧
      gpr t = setReg (gpr s) 2 ((dword s 2 <<< (0x5 : Nat)).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3647
    (shl_r32_imm8_effect_step 0x100003644 0xe2 0x5 (by decide) (by decide))
    (shl_r32_imm8_effect_exact 0x100003644 0xe2 0x5 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.flags,.rip]; simp; exact ne) rfl

theorem x3647 (h : CertCursor reduceCode origin s 0x3647) :
    ∃ t, CertCursor reduceCode origin t 0x364a ∧
      gpr t = setReg (gpr s) 2 ((dword s 2 ||| 0x5d).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x364a
    (or_r32_imm8_effect_step 0x100003647 0xca 0x5d (by decide) (by decide))
    (or_r32_imm8_effect_exact 0x100003647 0xca 0x5d (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.flags,.rip]; simp; exact ne) rfl

theorem x364a [DataModel σ] (h : CertCursor reduceCode origin s 0x364a) (rd : DataReadable s (gpr s 0 + 0) 1) :
    ∃ t, CertCursor reduceCode origin t 0x364d ∧
      gpr t = setReg (gpr s) 6 (((memLoad s.external (gpr s 0 + 0) 8).setWidth 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x364d
    (movzx_r32_m8_effect_step_data 0x10000364a 6 (.base 0 .none) (by decide) (by decide) (by decide))
    (movzx_r32_m8_effect_exact_data 0x10000364a 6 (.base 0 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem x364d (h : CertCursor reduceCode origin s 0x364d) :
    ∃ t, CertCursor reduceCode origin t 0x364f ∧
      gpr t = gpr s ∧
      cond t 5 = !(dword s 2 == dword s 6) := by
  obtain ⟨t,go,e⟩ := certExec h 0x364f
    (cmp_r32_r32_effect_step 0x10000364d 0xf2 (by decide))
    (cmp_r32_r32_effect_exact 0x10000364d 0xf2 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 2) (dword s 6) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

theorem x364f [DataModel σ] (h : CertCursor reduceCode origin s 0x364f) :
    ∃ t, CertCursor reduceCode origin t (if cond s 5 then 0x370f else 0x3655) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 5 then 0x370f else 0x3655)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000364f)
      (jcc_rel32_effect_step 0x10000364f 5 0xba) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000364f)
      (jcc_rel32_effect_exact 0x10000364f 5 0xba) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0x370f else pcAt 0x3655) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x3655 (h : CertCursor reduceCode origin s 0x3655) :
    ∃ t, CertCursor reduceCode origin t 0x3658 ∧
      gpr t = setReg (gpr s) 0 (gpr s 0 + 1) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3658
    (inc_r64_effect_step 0x100003655 0x48 0xc0 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x100003655 0x48 0xc0 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem x3658 [DataModel σ] (h : Binary.Site reduceCode s 0x3658)
    (w : DataWritable s (gpr s 5 + (-88#64)) 8) :
    ∃ t, Checked.PutBlock s t 0x365c (gpr s 5 + (-88#64)) (gpr s 0) := by
  refine Checked.putBlock (n := 64) h 0x365c w (gpr s 0)
    (mov_m64_r64_effect_step_data 0x100003658 0x48 (by decide) 0 (.base 5 (.d8 0xa8)) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x100003658 0x48 (by decide) 0 (.base 5 (.d8 0xa8)) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM64R64Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM64R64Effect]) rfl)

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked.AtomWalk
