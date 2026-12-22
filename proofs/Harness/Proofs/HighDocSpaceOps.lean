import Harness.Proofs.HighResponseFrame

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000

namespace JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open _root_.JobChannel.Harness
open Transport

namespace DocSteps
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u origin : X86.State σ}

theorem x31a8 [DataModel σ] (h : CertCursor docInitCode origin s 0x31a8) (rd : DataReadable s (gpr s 0 + 0) 1) :
    ∃ t, CertCursor docInitCode origin t 0x31ab ∧
      gpr t = setReg (gpr s) 2 (((memLoad s.external (gpr s 0 + 0) 8).setWidth 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x31ab
    (movzx_r32_m8_effect_step_data 0x1000031a8 2 (.base 0 .none) (by decide) (by decide) (by decide))
    (movzx_r32_m8_effect_exact_data 0x1000031a8 2 (.base 0 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem x31ab (h : CertCursor docInitCode origin s 0x31ab) :
    ∃ t, CertCursor docInitCode origin t 0x31b2 ∧
      gpr t = setReg (gpr s) 6 (0x1000291f0) := by
  obtain ⟨t,go,e⟩ := certExec h 0x31b2
    (lea_r64_effect_step 0x1000031ab 0x48 (by decide) 6 (.rip 0x2603e) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x1000031ab 0x48 (by decide) 6 (.rip 0x2603e) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem x31b2 [DataModel σ] (h : CertCursor docInitCode origin s 0x31b2) (rd : DataReadable s (gpr s 2 + (gpr s 6 <<< (0 : Nat)) + 0) 1) :
    ∃ t, CertCursor docInitCode origin t 0x31b6 ∧
      gpr t = gpr s ∧
      cond t 4 = (memLoad s.external (gpr s 2 + (gpr s 6 <<< (0 : Nat)) + 0) 8 == (0x0 : BitVec 8)) := by
  obtain ⟨t,go,e⟩ := certExec h 0x31b6
    (cmp_m8_imm8_effect_step_data 0x1000031b2 (.sib 2 (some 6) 0 .none) (by decide) (by decide) (by decide) 0x0)
    (cmp_m8_imm8_effect_exact_data 0x1000031b2 (.sib 2 (some 6) 0 .none) (by decide) (by decide) (by decide) 0x0)
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (memLoad s.external (gpr s 2 + (gpr s 6 <<< (0 : Nat)) + 0) 8) ((0x0 : BitVec 8)) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF]

theorem x31b6 [DataModel σ] (h : CertCursor docInitCode origin s 0x31b6) :
    ∃ t, CertCursor docInitCode origin t (if cond s 4 then 0x31cd else 0x31b8) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 4 then 0x31cd else 0x31b8)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000031b6)
      (jcc_rel8_effect_step 0x1000031b6 4 0x15) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000031b6)
      (jcc_rel8_effect_exact 0x1000031b6 4 0x15) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x31cd else pcAt 0x31b8) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x31b8 (h : CertCursor docInitCode origin s 0x31b8) :
    ∃ t, CertCursor docInitCode origin t 0x31bb ∧
      gpr t = setReg (gpr s) 0 (gpr s 0 + 1) := by
  obtain ⟨t,go,e⟩ := certExec h 0x31bb
    (inc_r64_effect_step 0x1000031b8 0x48 0xc0 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x1000031b8 0x48 0xc0 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem x31bb [DataModel σ] (h : Binary.Site docInitCode s 0x31bb)
    (w : DataWritable s (gpr s 5 + (-88#64)) 8) :
    ∃ t, Checked.PutBlock s t 0x31bf (gpr s 5 + (-88#64)) (gpr s 0) := by
  refine Checked.putBlock (n := 64) h 0x31bf w (gpr s 0)
    (mov_m64_r64_effect_step_data 0x1000031bb 0x48 (by decide) 0 (.base 5 (.d8 0xa8)) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x1000031bb 0x48 (by decide) 0 (.base 5 (.d8 0xa8)) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM64R64Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM64R64Effect]) rfl)

theorem x31bf (h : CertCursor docInitCode origin s 0x31bf) :
    ∃ t, CertCursor docInitCode origin t 0x31c2 ∧
      gpr t = gpr s ∧
      cond t 5 = !(gpr s 0 == gpr s 9) := by
  obtain ⟨t,go,e⟩ := certExec h 0x31c2
    (cmp_r64_r64_effect_step 0x1000031bf 0x4c 0xc8 (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x1000031bf 0x4c 0xc8 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (gpr s 0) (gpr s 9) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

theorem x31c2 [DataModel σ] (h : CertCursor docInitCode origin s 0x31c2) :
    ∃ t, CertCursor docInitCode origin t (if cond s 5 then 0x31a8 else 0x31c4) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 5 then 0x31a8 else 0x31c4)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000031c2)
      (jcc_rel8_effect_step 0x1000031c2 5 0xe4) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000031c2)
      (jcc_rel8_effect_exact 0x1000031c2 5 0xe4) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0x31a8 else pcAt 0x31c4) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x31c4 (h : CertCursor docInitCode origin s 0x31c4) :
    ∃ t, CertCursor docInitCode origin t 0x31c7 ∧
      gpr t = setReg (gpr s) 0 (gpr s 9) := by
  obtain ⟨t,go,e⟩ := certExec h 0x31c7
    (mov_r64_r64_effect_step 0x1000031c4 0x4c 0xc8 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x1000031c4 0x4c 0xc8 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem x31c7 [DataModel σ] [StackModel σ] (h : CertCursor docInitCode origin s 0x31c7) :
    ∃ t, CertCursor docInitCode origin t 0x31cd ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h 0x31cd
    (jmp_rel8_effect_step_data 0x1000031c7 0x4 (Nat.lt_of_lt_of_le (by decide) h.wide))
    (jmp_rel8_effect_exact_data 0x1000031c7 0x4 (Nat.lt_of_lt_of_le (by decide) h.wide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x3304 [DataModel σ] (h : CertCursor memberCode origin s 0x3304) (rd : DataReadable s (gpr s 0 + 0) 1) :
    ∃ t, CertCursor memberCode origin t 0x3307 ∧
      gpr t = setReg (gpr s) 2 (((memLoad s.external (gpr s 0 + 0) 8).setWidth 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3307
    (movzx_r32_m8_effect_step_data 0x100003304 2 (.base 0 .none) (by decide) (by decide) (by decide))
    (movzx_r32_m8_effect_exact_data 0x100003304 2 (.base 0 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem x3307 (h : CertCursor memberCode origin s 0x3307) :
    ∃ t, CertCursor memberCode origin t 0x330e ∧
      gpr t = setReg (gpr s) 6 (0x1000291f0) := by
  obtain ⟨t,go,e⟩ := certExec h 0x330e
    (lea_r64_effect_step 0x100003307 0x48 (by decide) 6 (.rip 0x25ee2) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100003307 0x48 (by decide) 6 (.rip 0x25ee2) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem x330e [DataModel σ] (h : CertCursor memberCode origin s 0x330e) (rd : DataReadable s (gpr s 2 + (gpr s 6 <<< (0 : Nat)) + 0) 1) :
    ∃ t, CertCursor memberCode origin t 0x3312 ∧
      gpr t = gpr s ∧
      cond t 4 = (memLoad s.external (gpr s 2 + (gpr s 6 <<< (0 : Nat)) + 0) 8 == (0x0 : BitVec 8)) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3312
    (cmp_m8_imm8_effect_step_data 0x10000330e (.sib 2 (some 6) 0 .none) (by decide) (by decide) (by decide) 0x0)
    (cmp_m8_imm8_effect_exact_data 0x10000330e (.sib 2 (some 6) 0 .none) (by decide) (by decide) (by decide) 0x0)
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (memLoad s.external (gpr s 2 + (gpr s 6 <<< (0 : Nat)) + 0) 8) ((0x0 : BitVec 8)) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF]

theorem x3312 [DataModel σ] (h : CertCursor memberCode origin s 0x3312) :
    ∃ t, CertCursor memberCode origin t (if cond s 4 then 0x3335 else 0x3314) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 4 then 0x3335 else 0x3314)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100003312)
      (jcc_rel8_effect_step 0x100003312 4 0x21) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100003312)
      (jcc_rel8_effect_exact 0x100003312 4 0x21) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x3335 else pcAt 0x3314) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x3314 (h : CertCursor memberCode origin s 0x3314) :
    ∃ t, CertCursor memberCode origin t 0x3317 ∧
      gpr t = setReg (gpr s) 0 (gpr s 0 + 1) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3317
    (inc_r64_effect_step 0x100003314 0x48 0xc0 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x100003314 0x48 0xc0 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem x3317 [DataModel σ] (h : Binary.Site memberCode s 0x3317)
    (w : DataWritable s (gpr s 5 + (-88#64)) 8) :
    ∃ t, Checked.PutBlock s t 0x331b (gpr s 5 + (-88#64)) (gpr s 0) := by
  refine Checked.putBlock (n := 64) h 0x331b w (gpr s 0)
    (mov_m64_r64_effect_step_data 0x100003317 0x48 (by decide) 0 (.base 5 (.d8 0xa8)) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x100003317 0x48 (by decide) 0 (.base 5 (.d8 0xa8)) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM64R64Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM64R64Effect]) rfl)

theorem x331b (h : CertCursor memberCode origin s 0x331b) :
    ∃ t, CertCursor memberCode origin t 0x331e ∧
      gpr t = gpr s ∧
      cond t 5 = !(gpr s 0 == gpr s 9) := by
  obtain ⟨t,go,e⟩ := certExec h 0x331e
    (cmp_r64_r64_effect_step 0x10000331b 0x4c 0xc8 (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x10000331b 0x4c 0xc8 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (gpr s 0) (gpr s 9) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

theorem x331e [DataModel σ] (h : CertCursor memberCode origin s 0x331e) :
    ∃ t, CertCursor memberCode origin t (if cond s 5 then 0x3304 else 0x3320) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 5 then 0x3304 else 0x3320)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000331e)
      (jcc_rel8_effect_step 0x10000331e 5 0xe4) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000331e)
      (jcc_rel8_effect_exact 0x10000331e 5 0xe4) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0x3304 else pcAt 0x3320) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x3320 (h : CertCursor memberCode origin s 0x3320) :
    ∃ t, CertCursor memberCode origin t 0x3323 ∧
      gpr t = setReg (gpr s) 0 (gpr s 9) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3323
    (mov_r64_r64_effect_step 0x100003320 0x4c 0xc8 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100003320 0x4c 0xc8 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem x3323 [DataModel σ] [StackModel σ] (h : CertCursor memberCode origin s 0x3323) :
    ∃ t, CertCursor memberCode origin t 0x3335 ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h 0x3335
    (jmp_rel8_effect_step_data 0x100003323 0x10 (Nat.lt_of_lt_of_le (by decide) h.wide))
    (jmp_rel8_effect_exact_data 0x100003323 0x10 (Nat.lt_of_lt_of_le (by decide) h.wide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x360b [DataModel σ] (h : CertCursor reduceCode origin s 0x360b) (rd : DataReadable s (gpr s 0 + 0) 1) :
    ∃ t, CertCursor reduceCode origin t 0x360e ∧
      gpr t = setReg (gpr s) 2 (((memLoad s.external (gpr s 0 + 0) 8).setWidth 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x360e
    (movzx_r32_m8_effect_step_data 0x10000360b 2 (.base 0 .none) (by decide) (by decide) (by decide))
    (movzx_r32_m8_effect_exact_data 0x10000360b 2 (.base 0 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem x360e (h : CertCursor reduceCode origin s 0x360e) :
    ∃ t, CertCursor reduceCode origin t 0x3615 ∧
      gpr t = setReg (gpr s) 6 (0x1000291f0) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3615
    (lea_r64_effect_step 0x10000360e 0x48 (by decide) 6 (.rip 0x25bdb) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x10000360e 0x48 (by decide) 6 (.rip 0x25bdb) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem x3615 [DataModel σ] (h : CertCursor reduceCode origin s 0x3615) (rd : DataReadable s (gpr s 2 + (gpr s 6 <<< (0 : Nat)) + 0) 1) :
    ∃ t, CertCursor reduceCode origin t 0x3619 ∧
      gpr t = gpr s ∧
      cond t 4 = (memLoad s.external (gpr s 2 + (gpr s 6 <<< (0 : Nat)) + 0) 8 == (0x0 : BitVec 8)) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3619
    (cmp_m8_imm8_effect_step_data 0x100003615 (.sib 2 (some 6) 0 .none) (by decide) (by decide) (by decide) 0x0)
    (cmp_m8_imm8_effect_exact_data 0x100003615 (.sib 2 (some 6) 0 .none) (by decide) (by decide) (by decide) 0x0)
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (memLoad s.external (gpr s 2 + (gpr s 6 <<< (0 : Nat)) + 0) 8) ((0x0 : BitVec 8)) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF]

theorem x3619 [DataModel σ] (h : CertCursor reduceCode origin s 0x3619) :
    ∃ t, CertCursor reduceCode origin t (if cond s 4 then 0x362a else 0x361b) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 4 then 0x362a else 0x361b)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100003619)
      (jcc_rel8_effect_step 0x100003619 4 0xf) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100003619)
      (jcc_rel8_effect_exact 0x100003619 4 0xf) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x362a else pcAt 0x361b) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x361b (h : CertCursor reduceCode origin s 0x361b) :
    ∃ t, CertCursor reduceCode origin t 0x361e ∧
      gpr t = setReg (gpr s) 0 (gpr s 0 + 1) := by
  obtain ⟨t,go,e⟩ := certExec h 0x361e
    (inc_r64_effect_step 0x10000361b 0x48 0xc0 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x10000361b 0x48 0xc0 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem x361e [DataModel σ] (h : Binary.Site reduceCode s 0x361e)
    (w : DataWritable s (gpr s 5 + (-88#64)) 8) :
    ∃ t, Checked.PutBlock s t 0x3622 (gpr s 5 + (-88#64)) (gpr s 0) := by
  refine Checked.putBlock (n := 64) h 0x3622 w (gpr s 0)
    (mov_m64_r64_effect_step_data 0x10000361e 0x48 (by decide) 0 (.base 5 (.d8 0xa8)) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x10000361e 0x48 (by decide) 0 (.base 5 (.d8 0xa8)) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM64R64Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM64R64Effect]) rfl)

theorem x3622 (h : CertCursor reduceCode origin s 0x3622) :
    ∃ t, CertCursor reduceCode origin t 0x3625 ∧
      gpr t = gpr s ∧
      cond t 5 = !(gpr s 0 == gpr s 9) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3625
    (cmp_r64_r64_effect_step 0x100003622 0x4c 0xc8 (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x100003622 0x4c 0xc8 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (gpr s 0) (gpr s 9) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

theorem x3625 [DataModel σ] (h : CertCursor reduceCode origin s 0x3625) :
    ∃ t, CertCursor reduceCode origin t (if cond s 5 then 0x360b else 0x3627) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 5 then 0x360b else 0x3627)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100003625)
      (jcc_rel8_effect_step 0x100003625 5 0xe4) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100003625)
      (jcc_rel8_effect_exact 0x100003625 5 0xe4) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0x360b else pcAt 0x3627) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x3627 (h : CertCursor reduceCode origin s 0x3627) :
    ∃ t, CertCursor reduceCode origin t 0x362a ∧
      gpr t = setReg (gpr s) 0 (gpr s 9) := by
  obtain ⟨t,go,e⟩ := certExec h 0x362a
    (mov_r64_r64_effect_step 0x100003627 0x4c 0xc8 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100003627 0x4c 0xc8 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem x3686 [DataModel σ] (h : CertCursor reduceCode origin s 0x3686) (rd : DataReadable s (gpr s 0 + 0) 1) :
    ∃ t, CertCursor reduceCode origin t 0x3689 ∧
      gpr t = setReg (gpr s) 6 (((memLoad s.external (gpr s 0 + 0) 8).setWidth 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3689
    (movzx_r32_m8_effect_step_data 0x100003686 6 (.base 0 .none) (by decide) (by decide) (by decide))
    (movzx_r32_m8_effect_exact_data 0x100003686 6 (.base 0 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem x3689 (h : CertCursor reduceCode origin s 0x3689) :
    ∃ t, CertCursor reduceCode origin t 0x3690 ∧
      gpr t = setReg (gpr s) 7 (0x1000291f0) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3690
    (lea_r64_effect_step 0x100003689 0x48 (by decide) 7 (.rip 0x25b60) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100003689 0x48 (by decide) 7 (.rip 0x25b60) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem x3690 [DataModel σ] (h : CertCursor reduceCode origin s 0x3690) (rd : DataReadable s (gpr s 6 + (gpr s 7 <<< (0 : Nat)) + 0) 1) :
    ∃ t, CertCursor reduceCode origin t 0x3694 ∧
      gpr t = gpr s ∧
      cond t 4 = (memLoad s.external (gpr s 6 + (gpr s 7 <<< (0 : Nat)) + 0) 8 == (0x0 : BitVec 8)) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3694
    (cmp_m8_imm8_effect_step_data 0x100003690 (.sib 6 (some 7) 0 .none) (by decide) (by decide) (by decide) 0x0)
    (cmp_m8_imm8_effect_exact_data 0x100003690 (.sib 6 (some 7) 0 .none) (by decide) (by decide) (by decide) 0x0)
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (memLoad s.external (gpr s 6 + (gpr s 7 <<< (0 : Nat)) + 0) 8) ((0x0 : BitVec 8)) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF]

theorem x3694 [DataModel σ] (h : CertCursor reduceCode origin s 0x3694) :
    ∃ t, CertCursor reduceCode origin t (if cond s 4 then 0x36a7 else 0x3696) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 4 then 0x36a7 else 0x3696)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100003694)
      (jcc_rel8_effect_step 0x100003694 4 0x11) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100003694)
      (jcc_rel8_effect_exact 0x100003694 4 0x11) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x36a7 else pcAt 0x3696) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x3696 (h : CertCursor reduceCode origin s 0x3696) :
    ∃ t, CertCursor reduceCode origin t 0x3699 ∧
      gpr t = setReg (gpr s) 0 (gpr s 0 + 1) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3699
    (inc_r64_effect_step 0x100003696 0x48 0xc0 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x100003696 0x48 0xc0 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem x3699 [DataModel σ] (h : Binary.Site reduceCode s 0x3699)
    (w : DataWritable s (gpr s 5 + (-88#64)) 8) :
    ∃ t, Checked.PutBlock s t 0x369d (gpr s 5 + (-88#64)) (gpr s 0) := by
  refine Checked.putBlock (n := 64) h 0x369d w (gpr s 0)
    (mov_m64_r64_effect_step_data 0x100003699 0x48 (by decide) 0 (.base 5 (.d8 0xa8)) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x100003699 0x48 (by decide) 0 (.base 5 (.d8 0xa8)) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM64R64Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM64R64Effect]) rfl)

theorem x369d (h : CertCursor reduceCode origin s 0x369d) :
    ∃ t, CertCursor reduceCode origin t 0x36a0 ∧
      gpr t = gpr s ∧
      cond t 5 = !(gpr s 0 == gpr s 9) := by
  obtain ⟨t,go,e⟩ := certExec h 0x36a0
    (cmp_r64_r64_effect_step 0x10000369d 0x4c 0xc8 (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x10000369d 0x4c 0xc8 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (gpr s 0) (gpr s 9) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

theorem x36a0 [DataModel σ] (h : CertCursor reduceCode origin s 0x36a0) :
    ∃ t, CertCursor reduceCode origin t (if cond s 5 then 0x3686 else 0x36a2) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 5 then 0x3686 else 0x36a2)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000036a0)
      (jcc_rel8_effect_step 0x1000036a0 5 0xe4) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000036a0)
      (jcc_rel8_effect_exact 0x1000036a0 5 0xe4) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0x3686 else pcAt 0x36a2) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x3761 [DataModel σ] (h : CertCursor reduceCode origin s 0x3761) (rd : DataReadable s (gpr s 0 + 0) 1) :
    ∃ t, CertCursor reduceCode origin t 0x3764 ∧
      gpr t = setReg (gpr s) 2 (((memLoad s.external (gpr s 0 + 0) 8).setWidth 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3764
    (movzx_r32_m8_effect_step_data 0x100003761 2 (.base 0 .none) (by decide) (by decide) (by decide))
    (movzx_r32_m8_effect_exact_data 0x100003761 2 (.base 0 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem x3764 [DataModel σ] (h : CertCursor reduceCode origin s 0x3764) (rd : DataReadable s (gpr s 2 + (gpr s 6 <<< (0 : Nat)) + 0) 1) :
    ∃ t, CertCursor reduceCode origin t 0x3768 ∧
      gpr t = gpr s ∧
      cond t 4 = (memLoad s.external (gpr s 2 + (gpr s 6 <<< (0 : Nat)) + 0) 8 == (0x0 : BitVec 8)) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3768
    (cmp_m8_imm8_effect_step_data 0x100003764 (.sib 2 (some 6) 0 .none) (by decide) (by decide) (by decide) 0x0)
    (cmp_m8_imm8_effect_exact_data 0x100003764 (.sib 2 (some 6) 0 .none) (by decide) (by decide) (by decide) 0x0)
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (memLoad s.external (gpr s 2 + (gpr s 6 <<< (0 : Nat)) + 0) 8) ((0x0 : BitVec 8)) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF]

theorem x3768 [DataModel σ] (h : CertCursor reduceCode origin s 0x3768) :
    ∃ t, CertCursor reduceCode origin t (if cond s 4 then 0x3778 else 0x376a) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 4 then 0x3778 else 0x376a)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100003768)
      (jcc_rel8_effect_step 0x100003768 4 0xe) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100003768)
      (jcc_rel8_effect_exact 0x100003768 4 0xe) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x3778 else pcAt 0x376a) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x376a (h : CertCursor reduceCode origin s 0x376a) :
    ∃ t, CertCursor reduceCode origin t 0x376d ∧
      gpr t = setReg (gpr s) 0 (gpr s 0 + 1) := by
  obtain ⟨t,go,e⟩ := certExec h 0x376d
    (inc_r64_effect_step 0x10000376a 0x48 0xc0 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x10000376a 0x48 0xc0 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem x376d [DataModel σ] (h : Binary.Site reduceCode s 0x376d)
    (w : DataWritable s (gpr s 5 + (-88#64)) 8) :
    ∃ t, Checked.PutBlock s t 0x3771 (gpr s 5 + (-88#64)) (gpr s 0) := by
  refine Checked.putBlock (n := 64) h 0x3771 w (gpr s 0)
    (mov_m64_r64_effect_step_data 0x10000376d 0x48 (by decide) 0 (.base 5 (.d8 0xa8)) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x10000376d 0x48 (by decide) 0 (.base 5 (.d8 0xa8)) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM64R64Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM64R64Effect]) rfl)

theorem x3771 (h : CertCursor reduceCode origin s 0x3771) :
    ∃ t, CertCursor reduceCode origin t 0x3774 ∧
      gpr t = gpr s ∧
      cond t 5 = !(gpr s 0 == gpr s 9) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3774
    (cmp_r64_r64_effect_step 0x100003771 0x4c 0xc8 (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x100003771 0x4c 0xc8 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (gpr s 0) (gpr s 9) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

theorem x3774 [DataModel σ] (h : CertCursor reduceCode origin s 0x3774) :
    ∃ t, CertCursor reduceCode origin t (if cond s 5 then 0x3761 else 0x3776) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 5 then 0x3761 else 0x3776)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100003774)
      (jcc_rel8_effect_step 0x100003774 5 0xeb) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100003774)
      (jcc_rel8_effect_exact 0x100003774 5 0xeb) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0x3761 else pcAt 0x3776) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

end DocSteps

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked
