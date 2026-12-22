import Harness.Proofs.HighResponseFrame
import Harness.Proofs.ProcessService.HighHistoryFrame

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

theorem x33ca (h : CertCursor atomCode origin s 0x33ca) :
    ∃ t, CertCursor atomCode origin t 0x33ce ∧
      gpr t = gpr s ∧
      cond t 4 = (octet s 6 == (0x74 : BitVec 8)) := by
  obtain ⟨t,go,e⟩ := certExec h 0x33ce
    (cmp_r8_imm8_rex_effect_step 0x1000033ca 0x40 0xfe 0x74 (by decide) (by decide) (by decide))
    (cmp_r8_imm8_rex_effect_exact 0x1000033ca 0x40 0xfe 0x74 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (octet s 6) ((0x74 : BitVec 8)) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF]

theorem x33ce (h : CertCursor atomCode origin s 0x33ce) :
    ∃ t, CertCursor atomCode origin t 0x33d5 ∧
      gpr t = setReg (gpr s) 2 (0x100027006) ∧
      cond t 4 = cond s 4 := by
  obtain ⟨t,go,e⟩ := certExec h 0x33d5
    (lea_r64_effect_step 0x1000033ce 0x48 (by decide) 2 (.rip 0x23c31) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x1000033ce 0x48 (by decide) 2 (.rip 0x23c31) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · refine written (t := t) (s := s) (d := 2) e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl
  · have f : CoreTransfer.status t = CoreTransfer.status s :=
      e.agrees.agree .flags (by change _ ∉ [Component.reg 2,.rip]; decide) rfl
    rw [CoreTransfer.cond,CoreTransfer.cond,f]

theorem x33d5 (h : CertCursor atomCode origin s 0x33d5) :
    ∃ t, CertCursor atomCode origin t 0x33dc ∧
      gpr t = setReg (gpr s) 7 (0x10002745a) ∧
      cond t 4 = cond s 4 := by
  obtain ⟨t,go,e⟩ := certExec h 0x33dc
    (lea_r64_effect_step 0x1000033d5 0x48 (by decide) 7 (.rip 0x2407e) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x1000033d5 0x48 (by decide) 7 (.rip 0x2407e) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · refine written (t := t) (s := s) (d := 7) e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl
  · have f : CoreTransfer.status t = CoreTransfer.status s :=
      e.agrees.agree .flags (by change _ ∉ [Component.reg 7,.rip]; decide) rfl
    rw [CoreTransfer.cond,CoreTransfer.cond,f]

theorem x33dc (h : CertCursor atomCode origin s 0x33dc) :
    ∃ t, CertCursor atomCode origin t 0x33e0 ∧
      gpr t = setReg (gpr s) 2 (if cond s 4 then gpr s 7 else gpr s 2) := by
  obtain ⟨t,go,e⟩ := certExec h 0x33e0
    (X86Proofs.Lift.StepEffect.atFlags fun c => (cmov_r64_r64_effect_step 0x1000033dc 4 0x48 (by decide) 0xd7 (by decide) c))
    (X86Proofs.Lift.StepExact.atFlags fun c => (cmov_r64_r64_effect_exact 0x1000033dc 4 0x48 (by decide) 0xd7 (by decide) c))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem x33e0 (h : CertCursor atomCode origin s 0x33e0) :
    ∃ t, CertCursor atomCode origin t 0x33e4 ∧
      gpr t = gpr s ∧
      cond t 4 = (octet s 6 == (0x6e : BitVec 8)) := by
  obtain ⟨t,go,e⟩ := certExec h 0x33e4
    (cmp_r8_imm8_rex_effect_step 0x1000033e0 0x40 0xfe 0x6e (by decide) (by decide) (by decide))
    (cmp_r8_imm8_rex_effect_exact 0x1000033e0 0x40 0xfe 0x6e (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (octet s 6) ((0x6e : BitVec 8)) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF]

theorem x33e4 (h : CertCursor atomCode origin s 0x33e4) :
    ∃ t, CertCursor atomCode origin t 0x33eb ∧
      gpr t = setReg (gpr s) 7 (0x100027280) ∧
      cond t 4 = cond s 4 := by
  obtain ⟨t,go,e⟩ := certExec h 0x33eb
    (lea_r64_effect_step 0x1000033e4 0x48 (by decide) 7 (.rip 0x23e95) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x1000033e4 0x48 (by decide) 7 (.rip 0x23e95) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · refine written (t := t) (s := s) (d := 7) e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl
  · have f : CoreTransfer.status t = CoreTransfer.status s :=
      e.agrees.agree .flags (by change _ ∉ [Component.reg 7,.rip]; decide) rfl
    rw [CoreTransfer.cond,CoreTransfer.cond,f]

theorem x33eb (h : CertCursor atomCode origin s 0x33eb) :
    ∃ t, CertCursor atomCode origin t 0x33ef ∧
      gpr t = setReg (gpr s) 2 (if cond s 4 then gpr s 7 else gpr s 2) := by
  obtain ⟨t,go,e⟩ := certExec h 0x33ef
    (X86Proofs.Lift.StepEffect.atFlags fun c => (cmov_r64_r64_effect_step 0x1000033eb 4 0x48 (by decide) 0xd7 (by decide) c))
    (X86Proofs.Lift.StepExact.atFlags fun c => (cmov_r64_r64_effect_exact 0x1000033eb 4 0x48 (by decide) 0xd7 (by decide) c))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem x33ef [DataModel σ] (h : CertCursor atomCode origin s 0x33ef) (rd : DataReadable s (gpr s 2 + 0) 1) :
    ∃ t, CertCursor atomCode origin t 0x33f2 ∧
      gpr t = setReg (gpr s) 7 (mergeGPR 8 (memLoad s.external (gpr s 2 + 0) 8) (gpr s 7)) := by
  obtain ⟨t,go,e⟩ := certExec h 0x33f2
    (mov_r8_m8_rex_effect_step_data 0x1000033ef 0x40 (by decide) 7 (.base 2 .none) (by decide) (by decide) (by decide))
    (mov_r8_m8_rex_effect_exact_data 0x1000033ef 0x40 (by decide) 7 (.base 2 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem x33f2 (h : CertCursor atomCode origin s 0x33f2) :
    ∃ t, CertCursor atomCode origin t 0x33f5 ∧
      gpr t = gpr s ∧
      cond t 4 = (octet s 7 == 0) := by
  obtain ⟨t,go,e⟩ := certExec h 0x33f5
    (test_r8_r8_rex_effect_step 0x1000033f2 0x40 0xff (by decide) (by decide))
    (test_r8_r8_rex_effect_exact 0x1000033f2 0x40 0xff (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((octet s 7 &&& octet s 7) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,f,BitVec.and_self]

theorem x33f5 [DataModel σ] (h : CertCursor atomCode origin s 0x33f5) :
    ∃ t, CertCursor atomCode origin t (if cond s 4 then 0x3426 else 0x33f7) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 4 then 0x3426 else 0x33f7)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000033f5)
      (jcc_rel8_effect_step 0x1000033f5 4 0x2f) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000033f5)
      (jcc_rel8_effect_exact 0x1000033f5 4 0x2f) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x3426 else pcAt 0x33f7) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x33f7 (h : CertCursor atomCode origin s 0x33f7) :
    ∃ t, CertCursor atomCode origin t 0x33fa ∧
      gpr t = setReg (gpr s) 2 (gpr s 2 + 1) := by
  obtain ⟨t,go,e⟩ := certExec h 0x33fa
    (inc_r64_effect_step 0x1000033f7 0x48 0xc2 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x1000033f7 0x48 0xc2 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.flags,.rip]; simp; exact ne) rfl

theorem x33fa (h : CertCursor atomCode origin s 0x33fa) :
    ∃ t, CertCursor atomCode origin t 0x33fd ∧
      gpr t = gpr s ∧
      cond t 4 = (gpr s 0 == gpr s 9) := by
  obtain ⟨t,go,e⟩ := certExec h 0x33fd
    (cmp_r64_r64_effect_step 0x1000033fa 0x4c 0xc8 (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x1000033fa 0x4c 0xc8 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (gpr s 0) (gpr s 9) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF]

theorem x33fd [DataModel σ] (h : CertCursor atomCode origin s 0x33fd) :
    ∃ t, CertCursor atomCode origin t (if cond s 4 then 0x3fa6 else 0x3403) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 4 then 0x3fa6 else 0x3403)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000033fd)
      (jcc_rel32_effect_step 0x1000033fd 4 0xba3) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000033fd)
      (jcc_rel32_effect_exact 0x1000033fd 4 0xba3) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x3fa6 else pcAt 0x3403) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x3403 (h : CertCursor atomCode origin s 0x3403) :
    ∃ t, CertCursor atomCode origin t 0x3407 ∧
      gpr t = setReg (gpr s) 7 (((octet s 7).signExtend 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3407
    (movsx_r32_r8_rex_effect_step 0x100003403 0x40 (by decide) 0xff (by decide))
    (movsx_r32_r8_rex_effect_exact 0x100003403 0x40 (by decide) 0xff (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem x3407 [DataModel σ] (h : CertCursor atomCode origin s 0x3407) (rd : DataReadable s (gpr s 0 + 0) 1) :
    ∃ t, CertCursor atomCode origin t 0x340b ∧
      gpr t = setReg (gpr s) 8 (((memLoad s.external (gpr s 0 + 0) 8).setWidth 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x340b
    (movzx_r32_m8_rex_effect_step_data 0x100003407 0x44 (by decide) 0 (.base 0 .none) (by decide) (by decide) (by decide))
    (movzx_r32_m8_rex_effect_exact_data 0x100003407 0x44 (by decide) 0 (.base 0 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 8) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 8,.rip]; simp; exact ne) rfl

theorem x340b (h : CertCursor atomCode origin s 0x340b) :
    ∃ t, CertCursor atomCode origin t 0x340e ∧
      gpr t = gpr s ∧
      cond t 5 = !(dword s 8 == dword s 7) := by
  obtain ⟨t,go,e⟩ := certExec h 0x340e
    (cmp_r32_r32_rex_effect_step 0x10000340b 0x41 0xf8 (by decide) (by decide))
    (cmp_r32_r32_rex_effect_exact 0x10000340b 0x41 0xf8 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 8) (dword s 7) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

theorem x340e [DataModel σ] (h : CertCursor atomCode origin s 0x340e) :
    ∃ t, CertCursor atomCode origin t (if cond s 5 then 0x3fa6 else 0x3414) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 5 then 0x3fa6 else 0x3414)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000340e)
      (jcc_rel32_effect_step 0x10000340e 5 0xb92) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000340e)
      (jcc_rel32_effect_exact 0x10000340e 5 0xb92) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0x3fa6 else pcAt 0x3414) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x3414 (h : CertCursor atomCode origin s 0x3414) :
    ∃ t, CertCursor atomCode origin t 0x3417 ∧
      gpr t = setReg (gpr s) 0 (gpr s 0 + 1) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3417
    (inc_r64_effect_step 0x100003414 0x48 0xc0 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x100003414 0x48 0xc0 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem x3417 [DataModel σ] (h : Binary.Site atomCode s 0x3417)
    (w : DataWritable s (gpr s 5 + (-88#64)) 8) :
    ∃ t, Checked.PutBlock s t 0x341b (gpr s 5 + (-88#64)) (gpr s 0) := by
  refine Checked.putBlock (n := 64) h 0x341b w (gpr s 0)
    (mov_m64_r64_effect_step_data 0x100003417 0x48 (by decide) 0 (.base 5 (.d8 0xa8)) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x100003417 0x48 (by decide) 0 (.base 5 (.d8 0xa8)) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM64R64Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM64R64Effect]) rfl)

theorem x341b [DataModel σ] (h : CertCursor atomCode origin s 0x341b) (rd : DataReadable s (gpr s 2 + 0) 1) :
    ∃ t, CertCursor atomCode origin t 0x341e ∧
      gpr t = setReg (gpr s) 7 (mergeGPR 8 (memLoad s.external (gpr s 2 + 0) 8) (gpr s 7)) := by
  obtain ⟨t,go,e⟩ := certExec h 0x341e
    (mov_r8_m8_rex_effect_step_data 0x10000341b 0x40 (by decide) 7 (.base 2 .none) (by decide) (by decide) (by decide))
    (mov_r8_m8_rex_effect_exact_data 0x10000341b 0x40 (by decide) 7 (.base 2 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem x341e (h : CertCursor atomCode origin s 0x341e) :
    ∃ t, CertCursor atomCode origin t 0x3421 ∧
      gpr t = setReg (gpr s) 2 (gpr s 2 + 1) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3421
    (inc_r64_effect_step 0x10000341e 0x48 0xc2 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x10000341e 0x48 0xc2 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.flags,.rip]; simp; exact ne) rfl

theorem x3421 (h : CertCursor atomCode origin s 0x3421) :
    ∃ t, CertCursor atomCode origin t 0x3424 ∧
      gpr t = gpr s ∧
      cond t 5 = !(octet s 7 == 0) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3424
    (test_r8_r8_rex_effect_step 0x100003421 0x40 0xff (by decide) (by decide))
    (test_r8_r8_rex_effect_exact 0x100003421 0x40 0xff (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((octet s 7 &&& octet s 7) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_5,f,BitVec.and_self]

theorem x3424 [DataModel σ] (h : CertCursor atomCode origin s 0x3424) :
    ∃ t, CertCursor atomCode origin t (if cond s 5 then 0x33fa else 0x3426) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 5 then 0x33fa else 0x3426)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100003424)
      (jcc_rel8_effect_step 0x100003424 5 0xd4) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100003424)
      (jcc_rel8_effect_exact 0x100003424 5 0xd4) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0x33fa else pcAt 0x3426) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x3426 (h : CertCursor atomCode origin s 0x3426) :
    ∃ t, CertCursor atomCode origin t 0x3428 ∧
      gpr t = setReg (gpr s) 7 ((dword s 7 ^^^ dword s 7).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3428
    (xor_r32_r32_effect_step 0x100003426 0xff (by decide))
    (xor_r32_r32_effect_exact 0x100003426 0xff (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.flags,.rip]; simp; exact ne) rfl

theorem x3428 (h : CertCursor atomCode origin s 0x3428) :
    ∃ t, CertCursor atomCode origin t 0x342c ∧
      gpr t = gpr s ∧
      cond t 4 = (octet s 6 == (0x74 : BitVec 8)) := by
  obtain ⟨t,go,e⟩ := certExec h 0x342c
    (cmp_r8_imm8_rex_effect_step 0x100003428 0x40 0xfe 0x74 (by decide) (by decide) (by decide))
    (cmp_r8_imm8_rex_effect_exact 0x100003428 0x40 0xfe 0x74 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (octet s 6) ((0x74 : BitVec 8)) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF]

theorem x342c (h : CertCursor atomCode origin s 0x342c) :
    ∃ t, CertCursor atomCode origin t 0x3430 ∧
      gpr t = setReg (gpr s) 7 (mergeGPR 8 (if cond s 4 then 1 else 0) (gpr s 7)) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3430
    (X86Proofs.Lift.StepEffect.atFlags fun c => (setcc_r8_rex_effect_step 0x10000342c 4 0x40 (by decide) 0xc7 (by decide) c))
    (X86Proofs.Lift.StepExact.atFlags fun c => (setcc_r8_rex_effect_exact 0x10000342c 4 0x40 (by decide) 0xc7 (by decide) c))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem x3430 (h : CertCursor atomCode origin s 0x3430) :
    ∃ t, CertCursor atomCode origin t 0x3433 ∧
      gpr t = setReg (gpr s) 7 ((dword s 7 + 0x7).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3433
    (add_r32_imm8_effect_step 0x100003430 0xc7 0x7 (by decide) (by decide))
    (add_r32_imm8_effect_exact 0x100003430 0xc7 0x7 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.flags,.rip]; simp; exact ne) rfl

theorem x3433 (h : CertCursor atomCode origin s 0x3433) :
    ∃ t, CertCursor atomCode origin t 0x3437 ∧
      gpr t = gpr s ∧
      cond t 4 = (octet s 6 == (0x6e : BitVec 8)) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3437
    (cmp_r8_imm8_rex_effect_step 0x100003433 0x40 0xfe 0x6e (by decide) (by decide) (by decide))
    (cmp_r8_imm8_rex_effect_exact 0x100003433 0x40 0xfe 0x6e (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (octet s 6) ((0x6e : BitVec 8)) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF]

theorem x3437 (h : CertCursor atomCode origin s 0x3437) :
    ∃ t, CertCursor atomCode origin t 0x343c ∧
      gpr t = setReg (gpr s) 2 (((0x4 : BitVec 32)).setWidth 64) ∧
      cond t 4 = cond s 4 := by
  obtain ⟨t,go,e⟩ := certExec h 0x343c
    (mov_r32_imm32_effect_step 0x100003437 0xba (by decide) 0x4)
    (mov_r32_imm32_effect_exact 0x100003437 0xba (by decide) 0x4)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · refine written (t := t) (s := s) (d := 2) e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl
  · have f : CoreTransfer.status t = CoreTransfer.status s :=
      e.agrees.agree .flags (by change _ ∉ [Component.reg 2,.rip]; decide) rfl
    rw [CoreTransfer.cond,CoreTransfer.cond,f]

theorem x343c (h : CertCursor atomCode origin s 0x343c) :
    ∃ t, CertCursor atomCode origin t 0x343f ∧
      gpr t = setReg (gpr s) 7 ((if cond s 4 then dword s 2 else dword s 7).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x343f
    (X86Proofs.Lift.StepEffect.atFlags fun c => (cmov_r32_r32_effect_step 0x10000343c 4 0xfa (by decide) c))
    (X86Proofs.Lift.StepExact.atFlags fun c => (cmov_r32_r32_effect_exact 0x10000343c 4 0xfa (by decide) c))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem x343f [DataModel σ] [StackModel σ] (h : CertCursor atomCode origin s 0x343f) :
    ∃ t, CertCursor atomCode origin t 0x3602 ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h 0x3602
    (jmp_rel32_effect_step_data 0x10000343f 0x1be (Nat.lt_of_lt_of_le (by decide) h.wide))
    (jmp_rel32_effect_exact_data 0x10000343f 0x1be (Nat.lt_of_lt_of_le (by decide) h.wide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x3444 (h : CertCursor atomCode origin s 0x3444) :
    ∃ t, CertCursor atomCode origin t 0x3448 ∧
      gpr t = setReg (gpr s) 6 ((gpr s 10 + (gpr s 15 <<< (2 : Nat)) + 0)) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3448
    (lea_r64_effect_step 0x100003444 0x4b (by decide) 6 (.sib 10 (some 15) 2 .none) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100003444 0x4b (by decide) 6 (.sib 10 (some 15) 2 .none) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem x3448 (h : CertCursor atomCode origin s 0x3448) :
    ∃ t, CertCursor atomCode origin t 0x344c ∧
      gpr t = setReg (gpr s) 6 (gpr s 6 + 0xc) := by
  obtain ⟨t,go,e⟩ := certExec h 0x344c
    (add_r64_imm8_effect_step 0x100003448 0x48 0xc6 0xc (by decide) (by decide) (by decide))
    (add_r64_imm8_effect_exact 0x100003448 0x48 0xc6 0xc (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.flags,.rip]; simp; exact ne) rfl

theorem x344c (h : CertCursor atomCode origin s 0x344c) :
    ∃ t, CertCursor atomCode origin t 0x3450 ∧
      gpr t = setReg (gpr s) 7 ((gpr s 5 + (-96#64))) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3450
    (lea_r64_effect_step 0x10000344c 0x48 (by decide) 7 (.base 5 (.d8 0xa0)) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x10000344c 0x48 (by decide) 7 (.base 5 (.d8 0xa0)) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem x3450 [DataModel σ] (h : Binary.Site atomCode s 0x3450)
    (w : DataWritable s (gpr s 5 + (-104#64)) 8) :
    ∃ t, Checked.PutBlock s t 0x3454 (gpr s 5 + (-104#64)) (gpr s 11) := by
  refine Checked.putBlock (n := 64) h 0x3454 w (gpr s 11)
    (mov_m64_r64_effect_step_data 0x100003450 0x4c (by decide) 3 (.base 5 (.d8 0x98)) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x100003450 0x4c (by decide) 3 (.base 5 (.d8 0x98)) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM64R64Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM64R64Effect]) rfl)

theorem x3454 (h : CertCursor atomCode origin s 0x3454) :
    ∃ t, CertCursor atomCode origin t 0x3457 ∧
      gpr t = setReg (gpr s) 12 (gpr s 1) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3457
    (mov_r64_r64_effect_step 0x100003454 0x49 0xcc (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100003454 0x49 0xcc (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 12) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 12,.rip]; simp; exact ne) rfl

theorem x3457 [DataModel σ] (h : Binary.Site atomCode s 0x3457)
    (w : DataWritable s (gpr s 5 + (-56#64)) 8) :
    ∃ t, Checked.PutBlock s t 0x345b (gpr s 5 + (-56#64)) (gpr s 13) := by
  refine Checked.putBlock (n := 64) h 0x345b w (gpr s 13)
    (mov_m64_r64_effect_step_data 0x100003457 0x4c (by decide) 5 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x100003457 0x4c (by decide) 5 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM64R64Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM64R64Effect]) rfl)

theorem x345b (h : CertCursor atomCode origin s 0x345b) :
    ∃ t, CertCursor atomCode origin t 0x345e ∧
      gpr t = setReg (gpr s) 13 (gpr s 10) := by
  obtain ⟨t,go,e⟩ := certExec h 0x345e
    (mov_r64_r64_effect_step 0x10000345b 0x4d 0xd5 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x10000345b 0x4d 0xd5 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 13) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 13,.rip]; simp; exact ne) rfl

theorem x345e [DataModel σ] [StackModel σ] (h : Binary.Site atomCode s 0x345e)
    (w : DataWritable s (pushAddr s) 8) : ∃ t, Pushed s t 0x40a2 (pcAt 0x3463) ∧ CertStep s t :=
  Checked.direct h w 0x40a2 0x3463 0xc3f rfl rfl rfl rfl (by decide)

theorem x3463 (h : CertCursor atomCode origin s 0x3463) :
    ∃ t, CertCursor atomCode origin t 0x3466 ∧
      gpr t = setReg (gpr s) 10 (gpr s 13) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3466
    (mov_r64_r64_effect_step 0x100003463 0x4d 0xea (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100003463 0x4d 0xea (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 10) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 10,.rip]; simp; exact ne) rfl

theorem x3466 [DataModel σ] (h : CertCursor atomCode origin s 0x3466) (rd : DataReadable s (gpr s 5 + (-56#64)) 8) :
    ∃ t, CertCursor atomCode origin t 0x346a ∧
      gpr t = setReg (gpr s) 13 (memLoad s.external (gpr s 5 + (-56#64)) 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x346a
    (mov_r64_m64_effect_step_data 0x100003466 0x4c (by decide) 5 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x100003466 0x4c (by decide) 5 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 13) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 13,.rip]; simp; exact ne) rfl

theorem x346a [DataModel σ] (h : CertCursor atomCode origin s 0x346a) (rd : DataReadable s (gpr s 5 + (-104#64)) 8) :
    ∃ t, CertCursor atomCode origin t 0x346e ∧
      gpr t = setReg (gpr s) 11 (memLoad s.external (gpr s 5 + (-104#64)) 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x346e
    (mov_r64_m64_effect_step_data 0x10000346a 0x4c (by decide) 3 (.base 5 (.d8 0x98)) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x10000346a 0x4c (by decide) 3 (.base 5 (.d8 0x98)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 11) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 11,.rip]; simp; exact ne) rfl

theorem x346e (h : CertCursor atomCode origin s 0x346e) :
    ∃ t, CertCursor atomCode origin t 0x3470 ∧
      gpr t = gpr s ∧
      cond t 4 = (dword s 0 == 0) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3470
    (test_r32_r32_effect_step 0x10000346e 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x10000346e 0xc0 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((dword s 0 &&& dword s 0) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,f,BitVec.and_self]

theorem x3470 [DataModel σ] (h : CertCursor atomCode origin s 0x3470) :
    ∃ t, CertCursor atomCode origin t (if cond s 4 then 0x3fa6 else 0x3476) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 4 then 0x3fa6 else 0x3476)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100003470)
      (jcc_rel32_effect_step 0x100003470 4 0xb30) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100003470)
      (jcc_rel32_effect_exact 0x100003470 4 0xb30) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x3fa6 else pcAt 0x3476) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x3476 (h : CertCursor atomCode origin s 0x3476) :
    ∃ t, CertCursor atomCode origin t 0x3479 ∧
      gpr t = setReg (gpr s) 1 (gpr s 12) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3479
    (mov_r64_r64_effect_step 0x100003476 0x4c 0xe1 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100003476 0x4c 0xe1 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem x3479 [DataModel σ] (h : CertCursor atomCode origin s 0x3479) (rd : DataReadable s (gpr s 5 + (-88#64)) 8) :
    ∃ t, CertCursor atomCode origin t 0x347d ∧
      gpr t = setReg (gpr s) 0 (memLoad s.external (gpr s 5 + (-88#64)) 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x347d
    (mov_r64_m64_effect_step_data 0x100003479 0x48 (by decide) 0 (.base 5 (.d8 0xa8)) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x100003479 0x48 (by decide) 0 (.base 5 (.d8 0xa8)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem x347d [DataModel σ] (h : CertCursor atomCode origin s 0x347d) (rd : DataReadable s (gpr s 5 + (-80#64)) 8) :
    ∃ t, CertCursor atomCode origin t 0x3481 ∧
      gpr t = setReg (gpr s) 9 (memLoad s.external (gpr s 5 + (-80#64)) 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3481
    (mov_r64_m64_effect_step_data 0x10000347d 0x4c (by decide) 1 (.base 5 (.d8 0xb0)) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x10000347d 0x4c (by decide) 1 (.base 5 (.d8 0xb0)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 9) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 9,.rip]; simp; exact ne) rfl

theorem x3481 (h : CertCursor atomCode origin s 0x3481) :
    ∃ t, CertCursor atomCode origin t 0x3486 ∧
      gpr t = setReg (gpr s) 7 (((0x3 : BitVec 32)).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3486
    (mov_r32_imm32_effect_step 0x100003481 0xbf (by decide) 0x3)
    (mov_r32_imm32_effect_exact 0x100003481 0xbf (by decide) 0x3)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem x3486 [DataModel σ] [StackModel σ] (h : CertCursor atomCode origin s 0x3486) :
    ∃ t, CertCursor atomCode origin t 0x3602 ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h 0x3602
    (jmp_rel32_effect_step_data 0x100003486 0x177 (Nat.lt_of_lt_of_le (by decide) h.wide))
    (jmp_rel32_effect_exact_data 0x100003486 0x177 (Nat.lt_of_lt_of_le (by decide) h.wide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked.AtomWalk
