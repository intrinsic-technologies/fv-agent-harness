import Harness.Proofs.HighResponseFrame

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

namespace JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked.Closing
open Transport
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open _root_.JobChannel.Harness

variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u origin : X86.State σ}

theorem x365c [DataModel σ] (h : CertCursor reduceCode origin s 0x365c) (rd : DataReadable s (gpr s 5 + (-64#64)) 8) :
    ∃ t, CertCursor reduceCode origin t 0x3660 ∧
      gpr t = setReg (gpr s) 2 (memLoad s.external (gpr s 5 + (-64#64)) 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3660
    (mov_r64_m64_effect_step_data 0x10000365c 0x48 (by decide) 2 (.base 5 (.d8 0xc0)) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x10000365c 0x48 (by decide) 2 (.base 5 (.d8 0xc0)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem x3660 [DataModel σ] (h : Binary.Site reduceCode s 0x3660)
    (w : DataWritable s (gpr s 10 + (gpr s 15 <<< (2 : Nat)) + 0x4) 4) :
    ∃ t, Checked.PutBlock s t 0x3665 (gpr s 10 + (gpr s 15 <<< (2 : Nat)) + 0x4) (dword s 2) := by
  refine Checked.putBlock (n := 32) h 0x3665 w (dword s 2)
    (mov_m32_r32_effect_step_data 0x100003660 0x43 (by decide) 2 (.sib 10 (some 15) 2 (.d8 0x4)) (by decide) (by decide) (by decide))
    (mov_m32_r32_effect_exact_data 0x100003660 0x43 (by decide) 2 (.sib 10 (some 15) 2 (.d8 0x4)) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM32R32Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM32R32Effect]) rfl)

theorem x3665 [DataModel σ] (h : CertCursor reduceCode origin s 0x3665) (rd : DataReadable s (gpr s 5 + (-96#64)) 8) :
    ∃ t, CertCursor reduceCode origin t 0x3669 ∧
      gpr t = setReg (gpr s) 2 (memLoad s.external (gpr s 5 + (-96#64)) 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3669
    (mov_r64_m64_effect_step_data 0x100003665 0x48 (by decide) 2 (.base 5 (.d8 0xa0)) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x100003665 0x48 (by decide) 2 (.base 5 (.d8 0xa0)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem x3669 (h : CertCursor reduceCode origin s 0x3669) :
    ∃ t, CertCursor reduceCode origin t 0x366b ∧
      gpr t = setReg (gpr s) 6 ((dword s 0).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x366b
    (mov_r32_r32_effect_step 0x100003669 0xc6 (by decide))
    (mov_r32_r32_effect_exact 0x100003669 0xc6 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem x366b (h : CertCursor reduceCode origin s 0x366b) :
    ∃ t, CertCursor reduceCode origin t 0x366d ∧
      gpr t = setReg (gpr s) 6 ((dword s 6 - dword s 2).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x366d
    (sub_r32_r32_effect_step 0x10000366b 0xd6 (by decide))
    (sub_r32_r32_effect_exact 0x10000366b 0xd6 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.flags,.rip]; simp; exact ne) rfl

theorem x366d [DataModel σ] (h : Binary.Site reduceCode s 0x366d)
    (w : DataWritable s (gpr s 10 + (gpr s 15 <<< (2 : Nat)) + 0x10) 4) :
    ∃ t, Checked.PutBlock s t 0x3672 (gpr s 10 + (gpr s 15 <<< (2 : Nat)) + 0x10) (dword s 6) := by
  refine Checked.putBlock (n := 32) h 0x3672 w (dword s 6)
    (mov_m32_r32_effect_step_data 0x10000366d 0x43 (by decide) 6 (.sib 10 (some 15) 2 (.d8 0x10)) (by decide) (by decide) (by decide))
    (mov_m32_r32_effect_exact_data 0x10000366d 0x43 (by decide) 6 (.sib 10 (some 15) 2 (.d8 0x10)) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM32R32Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM32R32Effect]) rfl)

theorem x3672 (h : CertCursor reduceCode origin s 0x3672) :
    ∃ t, CertCursor reduceCode origin t 0x3675 ∧
      gpr t = gpr s ∧
      cond t 4 = (dword s 8 == 0) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3675
    (test_r32_r32_rex_effect_step 0x100003672 0x45 0xc0 (by decide) (by decide))
    (test_r32_r32_rex_effect_exact 0x100003672 0x45 0xc0 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((dword s 8 &&& dword s 8) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,f,BitVec.and_self]

theorem x3675 [DataModel σ] (h : CertCursor reduceCode origin s 0x3675) :
    ∃ t, CertCursor reduceCode origin t (if cond s 4 then 0x3755 else 0x367b) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 4 then 0x3755 else 0x367b)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100003675)
      (jcc_rel32_effect_step 0x100003675 4 0xda) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100003675)
      (jcc_rel32_effect_exact 0x100003675 4 0xda) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x3755 else pcAt 0x367b) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x367b (h : CertCursor reduceCode origin s 0x367b) :
    ∃ t, CertCursor reduceCode origin t 0x367e ∧
      gpr t = setReg (gpr s) 8 ((dword s 8).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x367e
    (mov_r32_r32_rex_effect_step 0x10000367b 0x45 0xc0 (by decide) (by decide))
    (mov_r32_r32_rex_effect_exact 0x10000367b 0x45 0xc0 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 8) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 8,.rip]; simp; exact ne) rfl

theorem x367e (h : CertCursor reduceCode origin s 0x367e) :
    ∃ t, CertCursor reduceCode origin t 0x3681 ∧
      gpr t = setReg (gpr s) 15 (gpr s 8) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3681
    (mov_r64_r64_effect_step 0x10000367e 0x4d 0xc7 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x10000367e 0x4d 0xc7 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 15) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 15,.rip]; simp; exact ne) rfl

theorem x3681 (h : CertCursor reduceCode origin s 0x3681) :
    ∃ t, CertCursor reduceCode origin t 0x3684 ∧
      gpr t = gpr s ∧
      cond t 3 = !decide ((gpr s 0).toNat < (gpr s 9).toNat) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3684
    (cmp_r64_r64_effect_step 0x100003681 0x4c 0xc8 (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x100003681 0x4c 0xc8 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (gpr s 0) (gpr s 9) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_3,f,Refine.cmpSpec_CF]

theorem x3684 [DataModel σ] (h : CertCursor reduceCode origin s 0x3684) :
    ∃ t, CertCursor reduceCode origin t (if cond s 3 then 0x36a7 else 0x3686) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 3 then 0x36a7 else 0x3686)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100003684)
      (jcc_rel8_effect_step 0x100003684 3 0x21) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100003684)
      (jcc_rel8_effect_exact 0x100003684 3 0x21) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 3 then pcAt 0x36a7 else pcAt 0x3686) = _; cases cond s 3 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x36a2 [DataModel σ] [StackModel σ] (h : CertCursor reduceCode origin s 0x36a2) :
    ∃ t, CertCursor reduceCode origin t 0x3fa6 ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h 0x3fa6
    (jmp_rel32_effect_step_data 0x1000036a2 0x8ff (Nat.lt_of_lt_of_le (by decide) h.wide))
    (jmp_rel32_effect_exact_data 0x1000036a2 0x8ff (Nat.lt_of_lt_of_le (by decide) h.wide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x36a7 (h : CertCursor reduceCode origin s 0x36a7) :
    ∃ t, CertCursor reduceCode origin t 0x36aa ∧
      gpr t = gpr s ∧
      cond t 4 = (gpr s 0 == gpr s 9) := by
  obtain ⟨t,go,e⟩ := certExec h 0x36aa
    (cmp_r64_r64_effect_step 0x1000036a7 0x4c 0xc8 (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x1000036a7 0x4c 0xc8 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (gpr s 0) (gpr s 9) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF]

theorem x36aa [DataModel σ] (h : CertCursor reduceCode origin s 0x36aa) :
    ∃ t, CertCursor reduceCode origin t (if cond s 4 then 0x3fa6 else 0x36b0) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 4 then 0x3fa6 else 0x36b0)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000036aa)
      (jcc_rel32_effect_step 0x1000036aa 4 0x8f6) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000036aa)
      (jcc_rel32_effect_exact 0x1000036aa 4 0x8f6) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x3fa6 else pcAt 0x36b0) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x36b0 [DataModel σ] (h : CertCursor reduceCode origin s 0x36b0) (rd : DataReadable s (gpr s 0 + 0) 1) :
    ∃ t, CertCursor reduceCode origin t 0x36b3 ∧
      gpr t = setReg (gpr s) 7 (((memLoad s.external (gpr s 0 + 0) 8).setWidth 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x36b3
    (movzx_r32_m8_effect_step_data 0x1000036b0 7 (.base 0 .none) (by decide) (by decide) (by decide))
    (movzx_r32_m8_effect_exact_data 0x1000036b0 7 (.base 0 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem x36b3 (h : CertCursor reduceCode origin s 0x36b3) :
    ∃ t, CertCursor reduceCode origin t 0x36b6 ∧
      gpr t = gpr s ∧
      cond t 4 = (dword s 7 == (0x2c : BitVec 32)) := by
  obtain ⟨t,go,e⟩ := certExec h 0x36b6
    (cmp_r32_imm8_effect_step 0x1000036b3 0xff 0x2c (by decide) (by decide))
    (cmp_r32_imm8_effect_exact 0x1000036b3 0xff 0x2c (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 7) ((0x2c : BitVec 32)) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF]

theorem x36b6 [DataModel σ] (h : CertCursor reduceCode origin s 0x36b6) :
    ∃ t, CertCursor reduceCode origin t (if cond s 4 then 0x3749 else 0x36bc) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 4 then 0x3749 else 0x36bc)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000036b6)
      (jcc_rel32_effect_step 0x1000036b6 4 0x8d) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000036b6)
      (jcc_rel32_effect_exact 0x1000036b6 4 0x8d) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x3749 else pcAt 0x36bc) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x36bc [DataModel σ] (h : CertCursor reduceCode origin s 0x36bc) (rd : DataReadable s (gpr s 5 + (gpr s 15 <<< (2 : Nat)) + (-484#64)) 4) :
    ∃ t, CertCursor reduceCode origin t 0x36c4 ∧
      gpr t = setReg (gpr s) 6 ((memLoad s.external (gpr s 5 + (gpr s 15 <<< (2 : Nat)) + (-484#64)) 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x36c4
    (mov_r32_m32_effect_step_data 0x1000036bc 0x42 (by decide) 6 (.sib 5 (some 15) 2 (.d32 0xfffffe1c)) (by decide) (by decide) (by decide))
    (mov_r32_m32_effect_exact_data 0x1000036bc 0x42 (by decide) 6 (.sib 5 (some 15) 2 (.d32 0xfffffe1c)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem x36c4 (h : CertCursor reduceCode origin s 0x36c4) :
    ∃ t, CertCursor reduceCode origin t 0x36c8 ∧
      gpr t = setReg (gpr s) 6 ((gpr s 6 + (gpr s 6 <<< (2 : Nat)) + 0)) := by
  obtain ⟨t,go,e⟩ := certExec h 0x36c8
    (lea_r64_effect_step 0x1000036c4 0x48 (by decide) 6 (.sib 6 (some 6) 2 .none) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x1000036c4 0x48 (by decide) 6 (.sib 6 (some 6) 2 .none) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem x36c8 (h : CertCursor reduceCode origin s 0x36c8) :
    ∃ t, CertCursor reduceCode origin t 0x36cb ∧
      gpr t = setReg (gpr s) 8 ((dword s 8 ^^^ dword s 8).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x36cb
    (xor_r32_r32_rex_effect_step 0x1000036c8 0x45 0xc0 (by decide) (by decide))
    (xor_r32_r32_rex_effect_exact 0x1000036c8 0x45 0xc0 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 8) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 8,.flags,.rip]; simp; exact ne) rfl

theorem x36cb [DataModel σ] (h : CertCursor reduceCode origin s 0x36cb) (rd : DataReadable s (gpr s 10 + (gpr s 6 <<< (2 : Nat)) + 0) 4) :
    ∃ t, CertCursor reduceCode origin t 0x36d0 ∧
      gpr t = gpr s ∧
      cond t 4 = (memLoad s.external (gpr s 10 + (gpr s 6 <<< (2 : Nat)) + 0) 32 == (0x1 : BitVec 32)) := by
  obtain ⟨t,go,e⟩ := certExec h 0x36d0
    (cmp_m32_imm8_rex_effect_step_data 0x1000036cb 0x41 (by decide) (.sib 10 (some 6) 2 .none) (by decide) (by decide) (by decide) 0x1)
    (cmp_m32_imm8_rex_effect_exact_data 0x1000036cb 0x41 (by decide) (.sib 10 (some 6) 2 .none) (by decide) (by decide) (by decide) 0x1)
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (memLoad s.external (gpr s 10 + (gpr s 6 <<< (2 : Nat)) + 0) 32) ((0x1 : BitVec 32)) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF]

theorem x36d0 (h : CertCursor reduceCode origin s 0x36d0) :
    ∃ t, CertCursor reduceCode origin t 0x36d4 ∧
      gpr t = setReg (gpr s) 8 (mergeGPR 8 (if cond s 4 then 1 else 0) (gpr s 8)) := by
  obtain ⟨t,go,e⟩ := certExec h 0x36d4
    (X86Proofs.Lift.StepEffect.atFlags fun c => (setcc_r8_rex_effect_step 0x1000036d0 4 0x41 (by decide) 0xc0 (by decide) c))
    (X86Proofs.Lift.StepExact.atFlags fun c => (setcc_r8_rex_effect_exact 0x1000036d0 4 0x41 (by decide) 0xc0 (by decide) c))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 8) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 8,.rip]; simp; exact ne) rfl

theorem x36d4 (h : CertCursor reduceCode origin s 0x36d4) :
    ∃ t, CertCursor reduceCode origin t 0x36d8 ∧
      gpr t = setReg (gpr s) 8 ((dword s 8 <<< (0x5 : Nat)).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x36d8
    (shl_r32_imm8_rex_effect_step 0x1000036d4 0x41 0xe0 0x5 (by decide) (by decide) (by decide))
    (shl_r32_imm8_rex_effect_exact 0x1000036d4 0x41 0xe0 0x5 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 8) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 8,.flags,.rip]; simp; exact ne) rfl

theorem x36d8 (h : CertCursor reduceCode origin s 0x36d8) :
    ∃ t, CertCursor reduceCode origin t 0x36dc ∧
      gpr t = setReg (gpr s) 8 ((dword s 8 ||| 0x5d).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x36dc
    (or_r32_imm8_rex_effect_step 0x1000036d8 0x41 0xc8 0x5d (by decide) (by decide) (by decide))
    (or_r32_imm8_rex_effect_exact 0x1000036d8 0x41 0xc8 0x5d (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 8) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 8,.flags,.rip]; simp; exact ne) rfl

theorem x36dc (h : CertCursor reduceCode origin s 0x36dc) :
    ∃ t, CertCursor reduceCode origin t 0x36df ∧
      gpr t = gpr s ∧
      cond t 5 = !(dword s 8 == dword s 7) := by
  obtain ⟨t,go,e⟩ := certExec h 0x36df
    (cmp_r32_r32_rex_effect_step 0x1000036dc 0x41 0xf8 (by decide) (by decide))
    (cmp_r32_r32_rex_effect_exact 0x1000036dc 0x41 0xf8 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 8) (dword s 7) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

theorem x36df [DataModel σ] (h : CertCursor reduceCode origin s 0x36df) :
    ∃ t, CertCursor reduceCode origin t (if cond s 5 then 0x3fa6 else 0x36e5) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 5 then 0x3fa6 else 0x36e5)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000036df)
      (jcc_rel32_effect_step 0x1000036df 5 0x8c1) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000036df)
      (jcc_rel32_effect_exact 0x1000036df 5 0x8c1) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0x3fa6 else pcAt 0x36e5) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x36e5 (h : CertCursor reduceCode origin s 0x36e5) :
    ∃ t, CertCursor reduceCode origin t 0x36e8 ∧
      gpr t = setReg (gpr s) 8 (gpr s 15) := by
  obtain ⟨t,go,e⟩ := certExec h 0x36e8
    (mov_r64_r64_effect_step 0x1000036e5 0x4d 0xf8 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x1000036e5 0x4d 0xf8 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 8) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 8,.rip]; simp; exact ne) rfl

theorem x36e8 (h : CertCursor reduceCode origin s 0x36e8) :
    ∃ t, CertCursor reduceCode origin t 0x36eb ∧
      gpr t = setReg (gpr s) 8 (gpr s 8 - 0x1) := by
  obtain ⟨t,go,e⟩ := certExec h 0x36eb
    (dec_r64_effect_step 0x1000036e8 0x49 0xc8 (by decide) (by decide) (by decide))
    (dec_r64_effect_exact 0x1000036e8 0x49 0xc8 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 8) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 8,.flags,.rip]; simp; exact ne) rfl

theorem x36eb (h : CertCursor reduceCode origin s 0x36eb) :
    ∃ t, CertCursor reduceCode origin t 0x36ee ∧
      gpr t = setReg (gpr s) 0 (gpr s 0 + 1) := by
  obtain ⟨t,go,e⟩ := certExec h 0x36ee
    (inc_r64_effect_step 0x1000036eb 0x48 0xc0 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x1000036eb 0x48 0xc0 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem x36ee [DataModel σ] (h : Binary.Site reduceCode s 0x36ee)
    (w : DataWritable s (gpr s 5 + (-88#64)) 8) :
    ∃ t, Checked.PutBlock s t 0x36f2 (gpr s 5 + (-88#64)) (gpr s 0) := by
  refine Checked.putBlock (n := 64) h 0x36f2 w (gpr s 0)
    (mov_m64_r64_effect_step_data 0x1000036ee 0x48 (by decide) 0 (.base 5 (.d8 0xa8)) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x1000036ee 0x48 (by decide) 0 (.base 5 (.d8 0xa8)) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM64R64Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM64R64Effect]) rfl)

theorem x36f2 [DataModel σ] (h : CertCursor reduceCode origin s 0x36f2) (rd : DataReadable s (gpr s 5 + (-64#64)) 8) :
    ∃ t, CertCursor reduceCode origin t 0x36f6 ∧
      gpr t = setReg (gpr s) 7 (memLoad s.external (gpr s 5 + (-64#64)) 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x36f6
    (mov_r64_m64_effect_step_data 0x1000036f2 0x48 (by decide) 7 (.base 5 (.d8 0xc0)) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x1000036f2 0x48 (by decide) 7 (.base 5 (.d8 0xc0)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem x36f6 [DataModel σ] (h : Binary.Site reduceCode s 0x36f6)
    (w : DataWritable s (gpr s 10 + (gpr s 6 <<< (2 : Nat)) + 0x4) 4) :
    ∃ t, Checked.PutBlock s t 0x36fb (gpr s 10 + (gpr s 6 <<< (2 : Nat)) + 0x4) (dword s 7) := by
  refine Checked.putBlock (n := 32) h 0x36fb w (dword s 7)
    (mov_m32_r32_effect_step_data 0x1000036f6 0x41 (by decide) 7 (.sib 10 (some 6) 2 (.d8 0x4)) (by decide) (by decide) (by decide))
    (mov_m32_r32_effect_exact_data 0x1000036f6 0x41 (by decide) 7 (.sib 10 (some 6) 2 (.d8 0x4)) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM32R32Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM32R32Effect]) rfl)

theorem x36fb (h : CertCursor reduceCode origin s 0x36fb) :
    ∃ t, CertCursor reduceCode origin t 0x36fd ∧
      gpr t = setReg (gpr s) 7 ((dword s 0).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x36fd
    (mov_r32_r32_effect_step 0x1000036fb 0xc7 (by decide))
    (mov_r32_r32_effect_exact 0x1000036fb 0xc7 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem x36fd (h : CertCursor reduceCode origin s 0x36fd) :
    ∃ t, CertCursor reduceCode origin t 0x36ff ∧
      gpr t = setReg (gpr s) 7 ((dword s 7 - dword s 2).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x36ff
    (sub_r32_r32_effect_step 0x1000036fd 0xd7 (by decide))
    (sub_r32_r32_effect_exact 0x1000036fd 0xd7 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.flags,.rip]; simp; exact ne) rfl

theorem x36ff [DataModel σ] (h : Binary.Site reduceCode s 0x36ff)
    (w : DataWritable s (gpr s 10 + (gpr s 6 <<< (2 : Nat)) + 0x10) 4) :
    ∃ t, Checked.PutBlock s t 0x3704 (gpr s 10 + (gpr s 6 <<< (2 : Nat)) + 0x10) (dword s 7) := by
  refine Checked.putBlock (n := 32) h 0x3704 w (dword s 7)
    (mov_m32_r32_effect_step_data 0x1000036ff 0x41 (by decide) 7 (.sib 10 (some 6) 2 (.d8 0x10)) (by decide) (by decide) (by decide))
    (mov_m32_r32_effect_exact_data 0x1000036ff 0x41 (by decide) 7 (.sib 10 (some 6) 2 (.d8 0x10)) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM32R32Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM32R32Effect]) rfl)

theorem x3704 (h : CertCursor reduceCode origin s 0x3704) :
    ∃ t, CertCursor reduceCode origin t 0x3707 ∧
      gpr t = gpr s ∧
      cond t 5 = !(gpr s 8 == 0) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3707
    (test_r64_r64_effect_step 0x100003704 0x4d 0xc0 (by decide) (by decide))
    (test_r64_r64_effect_exact 0x100003704 0x4d 0xc0 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((gpr s 8 &&& gpr s 8) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_5,f,BitVec.and_self]

theorem x3707 [DataModel σ] (h : CertCursor reduceCode origin s 0x3707) :
    ∃ t, CertCursor reduceCode origin t (if cond s 5 then 0x367e else 0x370d) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 5 then 0x367e else 0x370d)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100003707)
      (jcc_rel32_effect_step 0x100003707 5 0xffffff71) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100003707)
      (jcc_rel32_effect_exact 0x100003707 5 0xffffff71) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0x367e else pcAt 0x370d) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x370d [DataModel σ] [StackModel σ] (h : CertCursor reduceCode origin s 0x370d) :
    ∃ t, CertCursor reduceCode origin t 0x3755 ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h 0x3755
    (jmp_rel8_effect_step_data 0x10000370d 0x46 (Nat.lt_of_lt_of_le (by decide) h.wide))
    (jmp_rel8_effect_exact_data 0x10000370d 0x46 (Nat.lt_of_lt_of_le (by decide) h.wide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x370f (h : CertCursor reduceCode origin s 0x370f) :
    ∃ t, CertCursor reduceCode origin t 0x3712 ∧
      gpr t = setReg (gpr s) 2 ((dword s 8).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3712
    (mov_r32_r32_rex_effect_step 0x10000370f 0x44 0xc2 (by decide) (by decide))
    (mov_r32_r32_rex_effect_exact 0x10000370f 0x44 0xc2 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem x3712 (h : CertCursor reduceCode origin s 0x3712) :
    ∃ t, CertCursor reduceCode origin t 0x3715 ∧
      gpr t = setReg (gpr s) 8 ((dword s 8 + 1).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3715
    (inc_r32_rex_effect_step 0x100003712 0x41 0xc0 (by decide) (by decide) (by decide))
    (inc_r32_rex_effect_exact 0x100003712 0x41 0xc0 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 8) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 8,.flags,.rip]; simp; exact ne) rfl

theorem x3715 [DataModel σ] (h : CertCursor reduceCode origin s 0x3715) (rd : DataReadable s (gpr s 5 + (-48#64)) 8) :
    ∃ t, CertCursor reduceCode origin t 0x3719 ∧
      gpr t = setReg (gpr s) 6 (memLoad s.external (gpr s 5 + (-48#64)) 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3719
    (mov_r64_m64_effect_step_data 0x100003715 0x48 (by decide) 6 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x100003715 0x48 (by decide) 6 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem x3719 [DataModel σ] (h : Binary.Site reduceCode s 0x3719)
    (w : DataWritable s (gpr s 5 + (gpr s 2 <<< (2 : Nat)) + (-480#64)) 4) :
    ∃ t, Checked.PutBlock s t 0x3720 (gpr s 5 + (gpr s 2 <<< (2 : Nat)) + (-480#64)) (dword s 6) := by
  refine Checked.putBlock (n := 32) h 0x3720 w (dword s 6)
    (mov_m32_r32_low_effect_step_data 0x100003719 6 (.sib 5 (some 2) 2 (.d32 0xfffffe20)) (by decide) (by decide) (by decide))
    (mov_m32_r32_low_effect_exact_data 0x100003719 6 (.sib 5 (some 2) 2 (.d32 0xfffffe20)) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM32R32LowEffect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM32R32LowEffect]) rfl)

theorem x3720 [DataModel σ] (h : Binary.Site reduceCode s 0x3720)
    (w : DataWritable s (gpr s 5 + (-72#64)) 8) :
    ∃ t, Checked.PutBlock s t 0x3724 (gpr s 5 + (-72#64)) (gpr s 8) := by
  refine Checked.putBlock (n := 64) h 0x3724 w (gpr s 8)
    (mov_m64_r64_effect_step_data 0x100003720 0x4c (by decide) 0 (.base 5 (.d8 0xb8)) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x100003720 0x4c (by decide) 0 (.base 5 (.d8 0xb8)) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM64R64Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM64R64Effect]) rfl)

theorem x3724 (h : CertCursor reduceCode origin s 0x3724) :
    ∃ t, CertCursor reduceCode origin t 0x3728 ∧
      gpr t = gpr s ∧
      cond t 4 = (dword s 8 == (0x40 : BitVec 32)) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3728
    (cmp_r32_imm8_rex_effect_step 0x100003724 0x41 0xf8 0x40 (by decide) (by decide) (by decide))
    (cmp_r32_imm8_rex_effect_exact 0x100003724 0x41 0xf8 0x40 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 8) ((0x40 : BitVec 32)) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF]

theorem x3728 [DataModel σ] (h : CertCursor reduceCode origin s 0x3728) :
    ∃ t, CertCursor reduceCode origin t (if cond s 4 then 0x3fa6 else 0x372e) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 4 then 0x3fa6 else 0x372e)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100003728)
      (jcc_rel32_effect_step 0x100003728 4 0x878) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100003728)
      (jcc_rel32_effect_exact 0x100003728 4 0x878) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x3fa6 else pcAt 0x372e) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x372e [DataModel σ] (h : CertCursor reduceCode origin s 0x372e) (rd : DataReadable s (gpr s 5 + (-48#64)) 8) :
    ∃ t, CertCursor reduceCode origin t 0x3736 ∧
      gpr t = gpr s ∧
      cond t 2 = decide ((memLoad s.external (gpr s 5 + (-48#64)) 64).toNat < ((0x10000 : Word)).toNat) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3736
    (cmp_m64_imm32_effect_step_data 0x10000372e 0x48 (by decide) (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide) 0x10000)
    (cmp_m64_imm32_effect_exact_data 0x10000372e 0x48 (by decide) (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide) 0x10000)
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (memLoad s.external (gpr s 5 + (-48#64)) 64) ((0x10000 : Word)) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_2,f,Refine.cmpSpec_CF]

theorem x3736 [DataModel σ] (h : CertCursor reduceCode origin s 0x3736) (rd : DataReadable s (gpr s 5 + (-64#64)) 8) :
    ∃ t, CertCursor reduceCode origin t 0x373a ∧
      gpr t = setReg (gpr s) 2 (memLoad s.external (gpr s 5 + (-64#64)) 64) ∧
      cond t 2 = cond s 2 := by
  obtain ⟨t,go,e⟩ := certExec h 0x373a
    (mov_r64_m64_effect_step_data 0x100003736 0x48 (by decide) 2 (.base 5 (.d8 0xc0)) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x100003736 0x48 (by decide) 2 (.base 5 (.d8 0xc0)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · refine written (t := t) (s := s) (d := 2) e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl
  · have f : CoreTransfer.status t = CoreTransfer.status s :=
      e.agrees.agree .flags (by change _ ∉ [Component.reg 2,.rip]; decide) rfl
    rw [CoreTransfer.cond,CoreTransfer.cond,f]

theorem x373a [DataModel σ] (h : Binary.Site reduceCode s 0x373a)
    (w : DataWritable s (gpr s 5 + (-48#64)) 8) :
    ∃ t, Checked.PutBlock s t 0x373e (gpr s 5 + (-48#64)) (gpr s 2) ∧ CoreTransfer.status t = CoreTransfer.status s := by
  obtain ⟨t,p,flags⟩ := Decode.x373a h w
  refine ⟨t,⟨p,certRecord h
    (mov_m64_r64_effect_step_data 0x10000373a 0x48 (by decide) 2 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x10000373a 0x48 (by decide) 2 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl p.next (by rw [p.rip]; decide)⟩,flags⟩

theorem x373e [DataModel σ] (h : CertCursor reduceCode origin s 0x373e) :
    ∃ t, CertCursor reduceCode origin t (if cond s 2 then 0x319f else 0x3744) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 2 then 0x319f else 0x3744)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000373e)
      (jcc_rel32_effect_step 0x10000373e 2 0xfffffa5b) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000373e)
      (jcc_rel32_effect_exact 0x10000373e 2 0xfffffa5b) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 2 then pcAt 0x319f else pcAt 0x3744) = _; cases cond s 2 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x3744 [DataModel σ] [StackModel σ] (h : CertCursor reduceCode origin s 0x3744) :
    ∃ t, CertCursor reduceCode origin t 0x3fa6 ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h 0x3fa6
    (jmp_rel32_effect_step_data 0x100003744 0x85d (Nat.lt_of_lt_of_le (by decide) h.wide))
    (jmp_rel32_effect_exact_data 0x100003744 0x85d (Nat.lt_of_lt_of_le (by decide) h.wide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x3749 (h : CertCursor reduceCode origin s 0x3749) :
    ∃ t, CertCursor reduceCode origin t 0x374c ∧
      gpr t = setReg (gpr s) 0 (gpr s 0 + 1) := by
  obtain ⟨t,go,e⟩ := certExec h 0x374c
    (inc_r64_effect_step 0x100003749 0x48 0xc0 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x100003749 0x48 0xc0 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem x374c [DataModel σ] (h : Binary.Site reduceCode s 0x374c)
    (w : DataWritable s (gpr s 5 + (-88#64)) 8) :
    ∃ t, Checked.PutBlock s t 0x3750 (gpr s 5 + (-88#64)) (gpr s 0) := by
  refine Checked.putBlock (n := 64) h 0x3750 w (gpr s 0)
    (mov_m64_r64_effect_step_data 0x10000374c 0x48 (by decide) 0 (.base 5 (.d8 0xa8)) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x10000374c 0x48 (by decide) 0 (.base 5 (.d8 0xa8)) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM64R64Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM64R64Effect]) rfl)

theorem x3750 (h : CertCursor reduceCode origin s 0x3750) :
    ∃ t, CertCursor reduceCode origin t 0x3753 ∧
      gpr t = setReg (gpr s) 8 (gpr s 15) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3753
    (mov_r64_r64_effect_step 0x100003750 0x4d 0xf8 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100003750 0x4d 0xf8 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 8) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 8,.rip]; simp; exact ne) rfl

theorem x3753 [DataModel σ] [StackModel σ] (h : CertCursor reduceCode origin s 0x3753) :
    ∃ t, CertCursor reduceCode origin t 0x3720 ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h 0x3720
    (jmp_rel8_effect_step_data 0x100003753 0xcb (Nat.lt_of_lt_of_le (by decide) h.wide))
    (jmp_rel8_effect_exact_data 0x100003753 0xcb (Nat.lt_of_lt_of_le (by decide) h.wide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x3755 (h : CertCursor reduceCode origin s 0x3755) :
    ∃ t, CertCursor reduceCode origin t 0x3758 ∧
      gpr t = gpr s ∧
      cond t 3 = !decide ((gpr s 0).toNat < (gpr s 9).toNat) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3758
    (cmp_r64_r64_effect_step 0x100003755 0x4c 0xc8 (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x100003755 0x4c 0xc8 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (gpr s 0) (gpr s 9) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_3,f,Refine.cmpSpec_CF]

theorem x3758 [DataModel σ] (h : CertCursor reduceCode origin s 0x3758) :
    ∃ t, CertCursor reduceCode origin t (if cond s 3 then 0x3778 else 0x375a) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 3 then 0x3778 else 0x375a)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100003758)
      (jcc_rel8_effect_step 0x100003758 3 0x1e) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100003758)
      (jcc_rel8_effect_exact 0x100003758 3 0x1e) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 3 then pcAt 0x3778 else pcAt 0x375a) = _; cases cond s 3 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x375a (h : CertCursor reduceCode origin s 0x375a) :
    ∃ t, CertCursor reduceCode origin t 0x3761 ∧
      gpr t = setReg (gpr s) 6 (0x1000291f0) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3761
    (lea_r64_effect_step 0x10000375a 0x48 (by decide) 6 (.rip 0x25a8f) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x10000375a 0x48 (by decide) 6 (.rip 0x25a8f) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem x3776 [DataModel σ] [StackModel σ] (h : CertCursor reduceCode origin s 0x3776) :
    ∃ t, CertCursor reduceCode origin t 0x3784 ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h 0x3784
    (jmp_rel8_effect_step_data 0x100003776 0xc (Nat.lt_of_lt_of_le (by decide) h.wide))
    (jmp_rel8_effect_exact_data 0x100003776 0xc (Nat.lt_of_lt_of_le (by decide) h.wide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x3778 (h : CertCursor reduceCode origin s 0x3778) :
    ∃ t, CertCursor reduceCode origin t 0x377b ∧
      gpr t = setReg (gpr s) 15 ((dword s 15 ^^^ dword s 15).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x377b
    (xor_r32_r32_rex_effect_step 0x100003778 0x45 0xff (by decide) (by decide))
    (xor_r32_r32_rex_effect_exact 0x100003778 0x45 0xff (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 15) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 15,.flags,.rip]; simp; exact ne) rfl

theorem x377b (h : CertCursor reduceCode origin s 0x377b) :
    ∃ t, CertCursor reduceCode origin t 0x377e ∧
      gpr t = gpr s ∧
      cond t 5 = !(gpr s 0 == gpr s 9) := by
  obtain ⟨t,go,e⟩ := certExec h 0x377e
    (cmp_r64_r64_effect_step 0x10000377b 0x4c 0xc8 (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x10000377b 0x4c 0xc8 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (gpr s 0) (gpr s 9) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

theorem x377e [DataModel σ] (h : CertCursor reduceCode origin s 0x377e) :
    ∃ t, CertCursor reduceCode origin t (if cond s 5 then 0x3fa9 else 0x3784) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 5 then 0x3fa9 else 0x3784)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000377e)
      (jcc_rel32_effect_step 0x10000377e 5 0x825) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000377e)
      (jcc_rel32_effect_exact 0x10000377e 5 0x825) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0x3fa9 else pcAt 0x3784) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked.Closing
