import Harness.Proofs.HighResponseFrame

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

namespace JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked.MemberWalk
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open _root_.JobChannel.Harness
open Transport

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [Translate_Linear_To_Physical.Semantics σ] [Handle_Vectored_Event.Semantics σ]
    [MemoryModel σ] {s origin : X86.State σ}

theorem x3282 [DataModel σ] (h : CertCursor memberCode origin s 0x3282) (rd : DataReadable s (gpr s 5 + (-48#64)) 8) :
    ∃ t, CertCursor memberCode origin t 0x3286 ∧
      gpr t = setReg (gpr s) 0 (memLoad s.external (gpr s 5 + (-48#64)) 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3286
    (mov_r64_m64_effect_step_data 0x100003282 0x48 (by decide) 0 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x100003282 0x48 (by decide) 0 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem x3286 (h : CertCursor memberCode origin s 0x3286) :
    ∃ t, CertCursor memberCode origin t 0x328a ∧
      gpr t = setReg (gpr s) 0 ((gpr s 0 + (gpr s 0 <<< (2 : Nat)) + 0)) := by
  obtain ⟨t,go,e⟩ := certExec h 0x328a
    (lea_r64_effect_step 0x100003286 0x48 (by decide) 0 (.sib 0 (some 0) 2 .none) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100003286 0x48 (by decide) 0 (.sib 0 (some 0) 2 .none) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem x328a [DataModel σ] (h : CertCursor memberCode origin s 0x328a) (rd : DataReadable s (gpr s 5 + (-64#64)) 8) :
    ∃ t, CertCursor memberCode origin t 0x328e ∧
      gpr t = setReg (gpr s) 1 (memLoad s.external (gpr s 5 + (-64#64)) 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x328e
    (mov_r64_m64_effect_step_data 0x10000328a 0x48 (by decide) 1 (.base 5 (.d8 0xc0)) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x10000328a 0x48 (by decide) 1 (.base 5 (.d8 0xc0)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem x328e [DataModel σ] (h : Binary.Site memberCode s 0x328e)
    (w : DataWritable s (gpr s 10 + (gpr s 0 <<< (2 : Nat)) + 0x8) 4) :
    ∃ t, Checked.PutBlock s t 0x3293 (gpr s 10 + (gpr s 0 <<< (2 : Nat)) + 0x8) (dword s 1) := by
  refine Checked.putBlock (n := 32) h 0x3293 w (dword s 1)
    (mov_m32_r32_effect_step_data 0x10000328e 0x41 (by decide) 1 (.sib 10 (some 0) 2 (.d8 0x8)) (by decide) (by decide) (by decide))
    (mov_m32_r32_effect_exact_data 0x10000328e 0x41 (by decide) 1 (.sib 10 (some 0) 2 (.d8 0x8)) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM32R32Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM32R32Effect]) rfl)

theorem x3293 [DataModel σ] (h : CertCursor memberCode origin s 0x3293) (rd : DataReadable s (gpr s 5 + (-88#64)) 8) :
    ∃ t, CertCursor memberCode origin t 0x3297 ∧
      gpr t = setReg (gpr s) 0 (memLoad s.external (gpr s 5 + (-88#64)) 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3297
    (mov_r64_m64_effect_step_data 0x100003293 0x48 (by decide) 0 (.base 5 (.d8 0xa8)) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x100003293 0x48 (by decide) 0 (.base 5 (.d8 0xa8)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem x3297 [DataModel σ] (h : CertCursor memberCode origin s 0x3297) (rd : DataReadable s (gpr s 5 + (-80#64)) 8) :
    ∃ t, CertCursor memberCode origin t 0x329b ∧
      gpr t = setReg (gpr s) 9 (memLoad s.external (gpr s 5 + (-80#64)) 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x329b
    (mov_r64_m64_effect_step_data 0x100003297 0x4c (by decide) 1 (.base 5 (.d8 0xb0)) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x100003297 0x4c (by decide) 1 (.base 5 (.d8 0xb0)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 9) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 9,.rip]; simp; exact ne) rfl

theorem x329b (h : CertCursor memberCode origin s 0x329b) :
    ∃ t, CertCursor memberCode origin t 0x329e ∧
      gpr t = gpr s ∧
      cond t 3 = !decide ((gpr s 0).toNat < (gpr s 9).toNat) := by
  obtain ⟨t,go,e⟩ := certExec h 0x329e
    (cmp_r64_r64_effect_step 0x10000329b 0x4c 0xc8 (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x10000329b 0x4c 0xc8 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (gpr s 0) (gpr s 9) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_3,f,Refine.cmpSpec_CF]

theorem x329e [DataModel σ] (h : CertCursor memberCode origin s 0x329e) :
    ∃ t, CertCursor memberCode origin t (if cond s 3 then 0x32d6 else 0x32a0) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 3 then 0x32d6 else 0x32a0)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000329e)
      (jcc_rel8_effect_step 0x10000329e 3 0x36) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000329e)
      (jcc_rel8_effect_exact 0x10000329e 3 0x36) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 3 then pcAt 0x32d6 else pcAt 0x32a0) = _; cases cond s 3 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x32a0 [DataModel σ] (h : CertCursor memberCode origin s 0x32a0) (rd : DataReadable s (gpr s 0 + 0) 1) :
    ∃ t, CertCursor memberCode origin t 0x32a3 ∧
      gpr t = setReg (gpr s) 2 (((memLoad s.external (gpr s 0 + 0) 8).setWidth 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x32a3
    (movzx_r32_m8_effect_step_data 0x1000032a0 2 (.base 0 .none) (by decide) (by decide) (by decide))
    (movzx_r32_m8_effect_exact_data 0x1000032a0 2 (.base 0 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem x32a3 (h : CertCursor memberCode origin s 0x32a3) :
    ∃ t, CertCursor memberCode origin t 0x32aa ∧
      gpr t = setReg (gpr s) 1 (0x1000291f0) := by
  obtain ⟨t,go,e⟩ := certExec h 0x32aa
    (lea_r64_effect_step 0x1000032a3 0x48 (by decide) 1 (.rip 0x25f46) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x1000032a3 0x48 (by decide) 1 (.rip 0x25f46) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem x32aa [DataModel σ] (h : CertCursor memberCode origin s 0x32aa) (rd : DataReadable s (gpr s 2 + (gpr s 1 <<< (0 : Nat)) + 0) 1) :
    ∃ t, CertCursor memberCode origin t 0x32ae ∧
      gpr t = gpr s ∧
      cond t 4 = (memLoad s.external (gpr s 2 + (gpr s 1 <<< (0 : Nat)) + 0) 8 == (0x0 : BitVec 8)) := by
  obtain ⟨t,go,e⟩ := certExec h 0x32ae
    (cmp_m8_imm8_effect_step_data 0x1000032aa (.sib 2 (some 1) 0 .none) (by decide) (by decide) (by decide) 0x0)
    (cmp_m8_imm8_effect_exact_data 0x1000032aa (.sib 2 (some 1) 0 .none) (by decide) (by decide) (by decide) 0x0)
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (memLoad s.external (gpr s 2 + (gpr s 1 <<< (0 : Nat)) + 0) 8) ((0x0 : BitVec 8)) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF]

theorem x32ae [DataModel σ] (h : CertCursor memberCode origin s 0x32ae) :
    ∃ t, CertCursor memberCode origin t (if cond s 4 then 0x32d2 else 0x32b0) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 4 then 0x32d2 else 0x32b0)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000032ae)
      (jcc_rel8_effect_step 0x1000032ae 4 0x22) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000032ae)
      (jcc_rel8_effect_exact 0x1000032ae 4 0x22) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x32d2 else pcAt 0x32b0) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x32b0 (h : CertCursor memberCode origin s 0x32b0) :
    ∃ t, CertCursor memberCode origin t 0x32b3 ∧
      gpr t = setReg (gpr s) 0 (gpr s 0 + 1) := by
  obtain ⟨t,go,e⟩ := certExec h 0x32b3
    (inc_r64_effect_step 0x1000032b0 0x48 0xc0 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x1000032b0 0x48 0xc0 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem x32b3 (h : CertCursor memberCode origin s 0x32b3) :
    ∃ t, CertCursor memberCode origin t 0x32b6 ∧
      gpr t = gpr s ∧
      cond t 4 = (gpr s 0 == gpr s 9) := by
  obtain ⟨t,go,e⟩ := certExec h 0x32b6
    (cmp_r64_r64_effect_step 0x1000032b3 0x4c 0xc8 (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x1000032b3 0x4c 0xc8 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (gpr s 0) (gpr s 9) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF]

theorem x32b6 [DataModel σ] (h : CertCursor memberCode origin s 0x32b6) :
    ∃ t, CertCursor memberCode origin t (if cond s 4 then 0x3fa6 else 0x32bc) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 4 then 0x3fa6 else 0x32bc)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000032b6)
      (jcc_rel32_effect_step 0x1000032b6 4 0xcea) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000032b6)
      (jcc_rel32_effect_exact 0x1000032b6 4 0xcea) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x3fa6 else pcAt 0x32bc) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x32bc [DataModel σ] (h : CertCursor memberCode origin s 0x32bc) (rd : DataReadable s (gpr s 0 + 0) 1) :
    ∃ t, CertCursor memberCode origin t 0x32bf ∧
      gpr t = setReg (gpr s) 2 (((memLoad s.external (gpr s 0 + 0) 8).setWidth 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x32bf
    (movzx_r32_m8_effect_step_data 0x1000032bc 2 (.base 0 .none) (by decide) (by decide) (by decide))
    (movzx_r32_m8_effect_exact_data 0x1000032bc 2 (.base 0 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem x32bf (h : CertCursor memberCode origin s 0x32bf) :
    ∃ t, CertCursor memberCode origin t 0x32c2 ∧
      gpr t = setReg (gpr s) 0 (gpr s 0 + 1) := by
  obtain ⟨t,go,e⟩ := certExec h 0x32c2
    (inc_r64_effect_step 0x1000032bf 0x48 0xc0 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x1000032bf 0x48 0xc0 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem x32c2 (h : CertCursor memberCode origin s 0x32c2) :
    ∃ t, CertCursor memberCode origin t 0x32c9 ∧
      gpr t = setReg (gpr s) 1 (0x1000291f0) := by
  obtain ⟨t,go,e⟩ := certExec h 0x32c9
    (lea_r64_effect_step 0x1000032c2 0x48 (by decide) 1 (.rip 0x25f27) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x1000032c2 0x48 (by decide) 1 (.rip 0x25f27) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem x32c9 [DataModel σ] (h : CertCursor memberCode origin s 0x32c9) (rd : DataReadable s (gpr s 2 + (gpr s 1 <<< (0 : Nat)) + 0) 1) :
    ∃ t, CertCursor memberCode origin t 0x32cd ∧
      gpr t = gpr s ∧
      cond t 5 = !(memLoad s.external (gpr s 2 + (gpr s 1 <<< (0 : Nat)) + 0) 8 == (0x0 : BitVec 8)) := by
  obtain ⟨t,go,e⟩ := certExec h 0x32cd
    (cmp_m8_imm8_effect_step_data 0x1000032c9 (.sib 2 (some 1) 0 .none) (by decide) (by decide) (by decide) 0x0)
    (cmp_m8_imm8_effect_exact_data 0x1000032c9 (.sib 2 (some 1) 0 .none) (by decide) (by decide) (by decide) 0x0)
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (memLoad s.external (gpr s 2 + (gpr s 1 <<< (0 : Nat)) + 0) 8) ((0x0 : BitVec 8)) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

theorem x32cd [DataModel σ] (h : CertCursor memberCode origin s 0x32cd) :
    ∃ t, CertCursor memberCode origin t (if cond s 5 then 0x32b3 else 0x32cf) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 5 then 0x32b3 else 0x32cf)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000032cd)
      (jcc_rel8_effect_step 0x1000032cd 5 0xe4) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000032cd)
      (jcc_rel8_effect_exact 0x1000032cd 5 0xe4) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0x32b3 else pcAt 0x32cf) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x32cf (h : CertCursor memberCode origin s 0x32cf) :
    ∃ t, CertCursor memberCode origin t 0x32d2 ∧
      gpr t = setReg (gpr s) 0 (gpr s 0 - 0x1) := by
  obtain ⟨t,go,e⟩ := certExec h 0x32d2
    (dec_r64_effect_step 0x1000032cf 0x48 0xc8 (by decide) (by decide) (by decide))
    (dec_r64_effect_exact 0x1000032cf 0x48 0xc8 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem x32d2 [DataModel σ] (h : Binary.Site memberCode s 0x32d2)
    (w : DataWritable s (gpr s 5 + (-88#64)) 8) :
    ∃ t, Checked.PutBlock s t 0x32d6 (gpr s 5 + (-88#64)) (gpr s 0) := by
  refine Checked.putBlock (n := 64) h 0x32d6 w (gpr s 0)
    (mov_m64_r64_effect_step_data 0x1000032d2 0x48 (by decide) 0 (.base 5 (.d8 0xa8)) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x1000032d2 0x48 (by decide) 0 (.base 5 (.d8 0xa8)) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM64R64Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM64R64Effect]) rfl)

theorem x32d6 (h : CertCursor memberCode origin s 0x32d6) :
    ∃ t, CertCursor memberCode origin t 0x32d9 ∧
      gpr t = gpr s ∧
      cond t 4 = (gpr s 0 == gpr s 9) := by
  obtain ⟨t,go,e⟩ := certExec h 0x32d9
    (cmp_r64_r64_effect_step 0x1000032d6 0x4c 0xc8 (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x1000032d6 0x4c 0xc8 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (gpr s 0) (gpr s 9) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF]

theorem x32d9 [DataModel σ] (h : CertCursor memberCode origin s 0x32d9) :
    ∃ t, CertCursor memberCode origin t (if cond s 4 then 0x3fa6 else 0x32df) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 4 then 0x3fa6 else 0x32df)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000032d9)
      (jcc_rel32_effect_step 0x1000032d9 4 0xcc7) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000032d9)
      (jcc_rel32_effect_exact 0x1000032d9 4 0xcc7) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x3fa6 else pcAt 0x32df) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x32df [DataModel σ] (h : CertCursor memberCode origin s 0x32df) (rd : DataReadable s (gpr s 0 + 0) 1) :
    ∃ t, CertCursor memberCode origin t 0x32e2 ∧
      gpr t = gpr s ∧
      cond t 5 = !(memLoad s.external (gpr s 0 + 0) 8 == (0x3a : BitVec 8)) := by
  obtain ⟨t,go,e⟩ := certExec h 0x32e2
    (cmp_m8_imm8_effect_step_data 0x1000032df (.base 0 .none) (by decide) (by decide) (by decide) 0x3a)
    (cmp_m8_imm8_effect_exact_data 0x1000032df (.base 0 .none) (by decide) (by decide) (by decide) 0x3a)
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (memLoad s.external (gpr s 0 + 0) 8) ((0x3a : BitVec 8)) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

theorem x32e2 [DataModel σ] (h : CertCursor memberCode origin s 0x32e2) :
    ∃ t, CertCursor memberCode origin t (if cond s 5 then 0x3fa6 else 0x32e8) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 5 then 0x3fa6 else 0x32e8)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000032e2)
      (jcc_rel32_effect_step 0x1000032e2 5 0xcbe) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000032e2)
      (jcc_rel32_effect_exact 0x1000032e2 5 0xcbe) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0x3fa6 else pcAt 0x32e8) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x32e8 (h : CertCursor memberCode origin s 0x32e8) :
    ∃ t, CertCursor memberCode origin t 0x32eb ∧
      gpr t = setReg (gpr s) 0 (gpr s 0 + 1) := by
  obtain ⟨t,go,e⟩ := certExec h 0x32eb
    (inc_r64_effect_step 0x1000032e8 0x48 0xc0 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x1000032e8 0x48 0xc0 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem x32eb [DataModel σ] (h : Binary.Site memberCode s 0x32eb)
    (w : DataWritable s (gpr s 5 + (-88#64)) 8) :
    ∃ t, Checked.PutBlock s t 0x32ef (gpr s 5 + (-88#64)) (gpr s 0) := by
  refine Checked.putBlock (n := 64) h 0x32ef w (gpr s 0)
    (mov_m64_r64_effect_step_data 0x1000032eb 0x48 (by decide) 0 (.base 5 (.d8 0xa8)) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x1000032eb 0x48 (by decide) 0 (.base 5 (.d8 0xa8)) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM64R64Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM64R64Effect]) rfl)

theorem x32ef (h : CertCursor memberCode origin s 0x32ef) :
    ∃ t, CertCursor memberCode origin t 0x32f2 ∧
      gpr t = gpr s ∧
      cond t 3 = !decide ((gpr s 0).toNat < (gpr s 9).toNat) := by
  obtain ⟨t,go,e⟩ := certExec h 0x32f2
    (cmp_r64_r64_effect_step 0x1000032ef 0x4c 0xc8 (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x1000032ef 0x4c 0xc8 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (gpr s 0) (gpr s 9) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_3,f,Refine.cmpSpec_CF]

theorem x32f2 [DataModel σ] (h : CertCursor memberCode origin s 0x32f2) :
    ∃ t, CertCursor memberCode origin t (if cond s 3 then 0x3325 else 0x32f4) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 3 then 0x3325 else 0x32f4)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000032f2)
      (jcc_rel8_effect_step 0x1000032f2 3 0x31) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000032f2)
      (jcc_rel8_effect_exact 0x1000032f2 3 0x31) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 3 then pcAt 0x3325 else pcAt 0x32f4) = _; cases cond s 3 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x32f4 [DataModel σ] (h : CertCursor memberCode origin s 0x32f4) (rd : DataReadable s (gpr s 5 + (-112#64)) 8) :
    ∃ t, CertCursor memberCode origin t 0x32f8 ∧
      gpr t = setReg (gpr s) 14 (memLoad s.external (gpr s 5 + (-112#64)) 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x32f8
    (mov_r64_m64_effect_step_data 0x1000032f4 0x4c (by decide) 6 (.base 5 (.d8 0x90)) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x1000032f4 0x4c (by decide) 6 (.base 5 (.d8 0x90)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 14) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 14,.rip]; simp; exact ne) rfl

theorem x32f8 [DataModel σ] (h : CertCursor memberCode origin s 0x32f8) (rd : DataReadable s (gpr s 5 + (-104#64)) 8) :
    ∃ t, CertCursor memberCode origin t 0x32fc ∧
      gpr t = setReg (gpr s) 11 (memLoad s.external (gpr s 5 + (-104#64)) 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x32fc
    (mov_r64_m64_effect_step_data 0x1000032f8 0x4c (by decide) 3 (.base 5 (.d8 0x98)) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x1000032f8 0x4c (by decide) 3 (.base 5 (.d8 0x98)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 11) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 11,.rip]; simp; exact ne) rfl

theorem x32fc [DataModel σ] (h : CertCursor memberCode origin s 0x32fc) (rd : DataReadable s (gpr s 5 + (-120#64)) 8) :
    ∃ t, CertCursor memberCode origin t 0x3300 ∧
      gpr t = setReg (gpr s) 1 (memLoad s.external (gpr s 5 + (-120#64)) 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3300
    (mov_r64_m64_effect_step_data 0x1000032fc 0x48 (by decide) 1 (.base 5 (.d8 0x88)) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x1000032fc 0x48 (by decide) 1 (.base 5 (.d8 0x88)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem x3300 [DataModel σ] (h : CertCursor memberCode origin s 0x3300) (rd : DataReadable s (gpr s 5 + (-56#64)) 8) :
    ∃ t, CertCursor memberCode origin t 0x3304 ∧
      gpr t = setReg (gpr s) 13 (memLoad s.external (gpr s 5 + (-56#64)) 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3304
    (mov_r64_m64_effect_step_data 0x100003300 0x4c (by decide) 5 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x100003300 0x4c (by decide) 5 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 13) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 13,.rip]; simp; exact ne) rfl

theorem x3325 [DataModel σ] (h : CertCursor memberCode origin s 0x3325) (rd : DataReadable s (gpr s 5 + (-112#64)) 8) :
    ∃ t, CertCursor memberCode origin t 0x3329 ∧
      gpr t = setReg (gpr s) 14 (memLoad s.external (gpr s 5 + (-112#64)) 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3329
    (mov_r64_m64_effect_step_data 0x100003325 0x4c (by decide) 6 (.base 5 (.d8 0x90)) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x100003325 0x4c (by decide) 6 (.base 5 (.d8 0x90)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 14) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 14,.rip]; simp; exact ne) rfl

theorem x3329 [DataModel σ] (h : CertCursor memberCode origin s 0x3329) (rd : DataReadable s (gpr s 5 + (-104#64)) 8) :
    ∃ t, CertCursor memberCode origin t 0x332d ∧
      gpr t = setReg (gpr s) 11 (memLoad s.external (gpr s 5 + (-104#64)) 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x332d
    (mov_r64_m64_effect_step_data 0x100003329 0x4c (by decide) 3 (.base 5 (.d8 0x98)) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x100003329 0x4c (by decide) 3 (.base 5 (.d8 0x98)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 11) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 11,.rip]; simp; exact ne) rfl

theorem x332d [DataModel σ] (h : CertCursor memberCode origin s 0x332d) (rd : DataReadable s (gpr s 5 + (-120#64)) 8) :
    ∃ t, CertCursor memberCode origin t 0x3331 ∧
      gpr t = setReg (gpr s) 1 (memLoad s.external (gpr s 5 + (-120#64)) 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3331
    (mov_r64_m64_effect_step_data 0x10000332d 0x48 (by decide) 1 (.base 5 (.d8 0x88)) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x10000332d 0x48 (by decide) 1 (.base 5 (.d8 0x88)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem x3331 [DataModel σ] (h : CertCursor memberCode origin s 0x3331) (rd : DataReadable s (gpr s 5 + (-56#64)) 8) :
    ∃ t, CertCursor memberCode origin t 0x3335 ∧
      gpr t = setReg (gpr s) 13 (memLoad s.external (gpr s 5 + (-56#64)) 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3335
    (mov_r64_m64_effect_step_data 0x100003331 0x4c (by decide) 5 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x100003331 0x4c (by decide) 5 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 13) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 13,.rip]; simp; exact ne) rfl

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked.MemberWalk
