import Harness.Proofs.ProcessService.HighHistoryFrame
import Harness.Proofs.HighResponseScope

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

namespace JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked.History
open scoped JobChannel.HTTPS.Agent.ServiceElf.Transport.DecoderScope
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open _root_.JobChannel.Harness

open Transport
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u origin : X86.State σ}

theorem x3fbf (h : CertCursor historyCode origin s 0x3fbf) :
    ∃ t, CertCursor historyCode origin t 0x3fc2 ∧
      gpr t = setReg (gpr s) 5 (gpr s 4) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3fc2
    (mov_r64_r64_effect_step 0x100003fbf 0x48 0xe5 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100003fbf 0x48 0xe5 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 5) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 5,.rip]; simp; exact ne) rfl

theorem x3fcb [DataModel σ] [StackModel σ] (h : Binary.Site historyCode s 0x3fcb)
    (w : DataWritable s (pushAddr s) 8) : ∃ t, Pushed s t 0x3fcc (gpr s 0) ∧ CertStep s t := by
  obtain ⟨t,p⟩ := Decode.x3fcb h w
  exact ⟨t,p,certRecord h
    (push_r64_effect_step_data 0x100003fcb 0x50 (by decide))
    (push_r64_effect_exact_data 0x100003fcb 0x50 (by decide))
    ⟨h.rip,w⟩ rfl rfl p.step (by rw [p.rip]; decide)⟩

theorem x3fcc (h : CertCursor historyCode origin s 0x3fcc) :
    ∃ t, CertCursor historyCode origin t 0x3fcf ∧
      gpr t = setReg (gpr s) 3 (gpr s 2) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3fcf
    (mov_r64_r64_effect_step 0x100003fcc 0x48 0xd3 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100003fcc 0x48 0xd3 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 3) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 3,.rip]; simp; exact ne) rfl

theorem x3fcf [DataModel σ] (h : CertCursor historyCode origin s 0x3fcf) (rd : DataReadable s 0x1008a7748 4) :
    ∃ t, CertCursor historyCode origin t 0x3fd5 ∧
      gpr t = setReg (gpr s) 2 ((memLoad s.external 0x1008a7748 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3fd5
    (mov_r32_m32_low_effect_step_data 0x100003fcf 2 (.rip 0x8a3773) (by decide) (by decide) (by decide))
    (mov_r32_m32_low_effect_exact_data 0x100003fcf 2 (.rip 0x8a3773) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem x3fd5 (h : CertCursor historyCode origin s 0x3fd5) :
    ∃ t, CertCursor historyCode origin t 0x3fd8 ∧
      gpr t = setReg (gpr s) 15 ((dword s 15 ^^^ dword s 15).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3fd8
    (xor_r32_r32_rex_effect_step 0x100003fd5 0x45 0xff (by decide) (by decide))
    (xor_r32_r32_rex_effect_exact 0x100003fd5 0x45 0xff (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 15) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 15,.flags,.rip]; simp; exact ne) rfl

theorem x3fd8 (h : CertCursor historyCode origin s 0x3fd8) :
    ∃ t, CertCursor historyCode origin t 0x3fda ∧
      gpr t = gpr s ∧
      cond t 5 = !(dword s 2 == dword s 6) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3fda
    (cmp_r32_r32_effect_step 0x100003fd8 0xf2 (by decide))
    (cmp_r32_r32_effect_exact 0x100003fd8 0xf2 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 2) (dword s 6) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

theorem x3fda [DataModel σ] (h : CertCursor historyCode origin s 0x3fda) :
    ∃ t, CertCursor historyCode origin t (if cond s 5 then 0x4090 else 0x3fe0) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 5 then 0x4090 else 0x3fe0)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100003fda)
      (jcc_rel32_effect_step 0x100003fda 5 0xb0) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100003fda)
      (jcc_rel32_effect_exact 0x100003fda 5 0xb0) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0x4090 else pcAt 0x3fe0) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x3fe0 (h : CertCursor historyCode origin s 0x3fe0) :
    ∃ t, CertCursor historyCode origin t 0x3fe3 ∧
      gpr t = gpr s ∧
      cond t 4 = (gpr s 3 == 0) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3fe3
    (test_r64_r64_effect_step 0x100003fe0 0x48 0xdb (by decide) (by decide))
    (test_r64_r64_effect_exact 0x100003fe0 0x48 0xdb (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((gpr s 3 &&& gpr s 3) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,f,BitVec.and_self]

theorem x3fe3 [DataModel σ] (h : CertCursor historyCode origin s 0x3fe3) :
    ∃ t, CertCursor historyCode origin t (if cond s 4 then 0x4090 else 0x3fe9) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 4 then 0x4090 else 0x3fe9)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100003fe3)
      (jcc_rel32_effect_step 0x100003fe3 4 0xa7) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100003fe3)
      (jcc_rel32_effect_exact 0x100003fe3 4 0xa7) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x4090 else pcAt 0x3fe9) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x3fe9 (h : CertCursor historyCode origin s 0x3fe9) :
    ∃ t, CertCursor historyCode origin t 0x3fec ∧
      gpr t = setReg (gpr s) 0 (gpr s 7) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3fec
    (mov_r64_r64_effect_step 0x100003fe9 0x48 0xf8 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100003fe9 0x48 0xf8 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem x3fec (h : CertCursor historyCode origin s 0x3fec) :
    ∃ t, CertCursor historyCode origin t 0x3fef ∧
      gpr t = gpr s ∧
      cond t 4 = (gpr s 7 == 0) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3fef
    (test_r64_r64_effect_step 0x100003fec 0x48 0xff (by decide) (by decide))
    (test_r64_r64_effect_exact 0x100003fec 0x48 0xff (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((gpr s 7 &&& gpr s 7) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,f,BitVec.and_self]

theorem x3fef [DataModel σ] (h : CertCursor historyCode origin s 0x3fef) :
    ∃ t, CertCursor historyCode origin t (if cond s 4 then 0x4090 else 0x3ff5) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 4 then 0x4090 else 0x3ff5)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100003fef)
      (jcc_rel32_effect_step 0x100003fef 4 0x9b) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100003fef)
      (jcc_rel32_effect_exact 0x100003fef 4 0x9b) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x4090 else pcAt 0x3ff5) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x3ff5 (h : CertCursor historyCode origin s 0x3ff5) :
    ∃ t, CertCursor historyCode origin t 0x3ff7 ∧
      gpr t = gpr s ∧
      cond t 4 = (dword s 2 == 0) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3ff7
    (test_r32_r32_effect_step 0x100003ff5 0xd2 (by decide))
    (test_r32_r32_effect_exact 0x100003ff5 0xd2 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((dword s 2 &&& dword s 2) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,f,BitVec.and_self]

theorem x3ff7 [DataModel σ] (h : CertCursor historyCode origin s 0x3ff7) :
    ∃ t, CertCursor historyCode origin t (if cond s 4 then 0x4090 else 0x3ffd) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 4 then 0x4090 else 0x3ffd)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100003ff7)
      (jcc_rel32_effect_step 0x100003ff7 4 0x93) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100003ff7)
      (jcc_rel32_effect_exact 0x100003ff7 4 0x93) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x4090 else pcAt 0x3ffd) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x3ffd [DataModel σ] (h : CertCursor historyCode origin s 0x3ffd) (rd : DataReadable s 0x100de7774 4) :
    ∃ t, CertCursor historyCode origin t 0x4003 ∧
      gpr t = gpr s ∧
      cond t 7 = !decide ((memLoad s.external 0x100de7774 32).toNat ≤ (dword s 1).toNat) := by
  obtain ⟨t,go,e⟩ := certExec h 0x4003
    (cmp_m32_r32_effect_step_data 0x100003ffd 1 (.rip 0xde3771) (by decide) (by decide) (by decide))
    (cmp_m32_r32_effect_exact_data 0x100003ffd 1 (.rip 0xde3771) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (memLoad s.external 0x100de7774 32) (dword s 1) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_7,f,Refine.cmpSpec_CF,cmpSpec_ZF,Refine.toNat_lt_or_beq]

theorem x4003 [DataModel σ] (h : CertCursor historyCode origin s 0x4003) :
    ∃ t, CertCursor historyCode origin t (if cond s 7 then 0x4090 else 0x4009) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 7 then 0x4090 else 0x4009)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100004003)
      (jcc_rel32_effect_step 0x100004003 7 0x87) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100004003)
      (jcc_rel32_effect_exact 0x100004003 7 0x87) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 7 then pcAt 0x4090 else pcAt 0x4009) = _; cases cond s 7 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x4009 (h : CertCursor historyCode origin s 0x4009) :
    ∃ t, CertCursor historyCode origin t 0x400b ∧
      gpr t = setReg (gpr s) 2 ((dword s 6).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x400b
    (mov_r32_r32_effect_step 0x100004009 0xf2 (by decide))
    (mov_r32_r32_effect_exact 0x100004009 0xf2 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem x400b (h : CertCursor historyCode origin s 0x400b) :
    ∃ t, CertCursor historyCode origin t 0x4012 ∧
      gpr t = setReg (gpr s) 7 (0x1009e7770) := by
  obtain ⟨t,go,e⟩ := certExec h 0x4012
    (lea_r64_effect_step 0x10000400b 0x48 (by decide) 7 (.rip 0x9e375e) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x10000400b 0x48 (by decide) 7 (.rip 0x9e375e) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem x4012 (h : CertCursor historyCode origin s 0x4012) :
    ∃ t, CertCursor historyCode origin t 0x4015 ∧
      gpr t = setReg (gpr s) 6 (gpr s 0) := by
  obtain ⟨t,go,e⟩ := certExec h 0x4015
    (mov_r64_r64_effect_step 0x100004012 0x48 0xc6 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100004012 0x48 0xc6 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem x4015 [DataModel σ] [StackModel σ] (h : Binary.Site historyCode s 0x4015)
    (w : DataWritable s (pushAddr s) 8) : ∃ t, Pushed s t 0x9e (pcAt 0x401a) ∧ CertStep s t :=
  Checked.direct h w 0x9e 0x401a 0xffffc084 rfl rfl rfl rfl (by decide)

theorem x401a (h : CertCursor historyCode origin s 0x401a) :
    ∃ t, CertCursor historyCode origin t 0x401c ∧
      gpr t = gpr s ∧
      cond t 5 = !(dword s 0 == 0) := by
  obtain ⟨t,go,e⟩ := certExec h 0x401c
    (test_r32_r32_effect_step 0x10000401a 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x10000401a 0xc0 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((dword s 0 &&& dword s 0) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_5,f,BitVec.and_self]

theorem x401c [DataModel σ] (h : CertCursor historyCode origin s 0x401c) :
    ∃ t, CertCursor historyCode origin t (if cond s 5 then 0x4090 else 0x401e) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 5 then 0x4090 else 0x401e)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000401c)
      (jcc_rel8_effect_step 0x10000401c 5 0x72) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000401c)
      (jcc_rel8_effect_exact 0x10000401c 5 0x72) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0x4090 else pcAt 0x401e) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x401e [DataModel σ] (h : CertCursor historyCode origin s 0x401e) (rd : DataReadable s 0x100de7770 4) :
    ∃ t, CertCursor historyCode origin t 0x4024 ∧
      gpr t = setReg (gpr s) 0 ((memLoad s.external 0x100de7770 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x4024
    (mov_r32_m32_low_effect_step_data 0x10000401e 0 (.rip 0xde374c) (by decide) (by decide) (by decide))
    (mov_r32_m32_low_effect_exact_data 0x10000401e 0 (.rip 0xde374c) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem x4024 (h : CertCursor historyCode origin s 0x4024) :
    ∃ t, CertCursor historyCode origin t 0x4028 ∧
      gpr t = setReg (gpr s) 12 (((gpr s 0 + 0x1).setWidth 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x4028
    (lea_r32_rex_effect_step 0x100004024 0x44 (by decide) 4 (.base 0 (.d8 0x1)) (by decide) (by decide) (by decide))
    (lea_r32_rex_effect_exact 0x100004024 0x44 (by decide) 4 (.base 0 (.d8 0x1)) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 12) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 12,.rip]; simp; exact ne) rfl

theorem x4028 (h : CertCursor historyCode origin s 0x4028) :
    ∃ t, CertCursor historyCode origin t 0x402c ∧
      gpr t = setReg (gpr s) 0 ((gpr s 0 + (gpr s 0 <<< (2 : Nat)) + 0)) := by
  obtain ⟨t,go,e⟩ := certExec h 0x402c
    (lea_r64_effect_step 0x100004028 0x48 (by decide) 0 (.sib 0 (some 0) 2 .none) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100004028 0x48 (by decide) 0 (.sib 0 (some 0) 2 .none) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem x402c (h : CertCursor historyCode origin s 0x402c) :
    ∃ t, CertCursor historyCode origin t 0x4033 ∧
      gpr t = setReg (gpr s) 13 (0x1008a7750) := by
  obtain ⟨t,go,e⟩ := certExec h 0x4033
    (lea_r64_effect_step 0x10000402c 0x4c (by decide) 5 (.rip 0x8a371d) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x10000402c 0x4c (by decide) 5 (.rip 0x8a371d) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 13) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 13,.rip]; simp; exact ne) rfl

theorem x4033 [DataModel σ] (h : CertCursor historyCode origin s 0x4033) (rd : DataReadable s (gpr s 13 + (gpr s 0 <<< (2 : Nat)) + 0x4) 4) :
    ∃ t, CertCursor historyCode origin t 0x4038 ∧
      gpr t = gpr s ∧
      cond t 3 = !decide ((dword s 12).toNat < (memLoad s.external (gpr s 13 + (gpr s 0 <<< (2 : Nat)) + 0x4) 32).toNat) := by
  obtain ⟨t,go,e⟩ := certExec h 0x4038
    (cmp_r32_m32_rex_effect_step_data 0x100004033 0x45 (by decide) 4 (.sib 13 (some 0) 2 (.d8 0x4)) (by decide) (by decide) (by decide))
    (cmp_r32_m32_rex_effect_exact_data 0x100004033 0x45 (by decide) 4 (.sib 13 (some 0) 2 (.d8 0x4)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 12) (memLoad s.external (gpr s 13 + (gpr s 0 <<< (2 : Nat)) + 0x4) 32) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_3,f,Refine.cmpSpec_CF]

theorem x4038 [DataModel σ] (h : CertCursor historyCode origin s 0x4038) :
    ∃ t, CertCursor historyCode origin t (if cond s 3 then 0x4089 else 0x403a) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 3 then 0x4089 else 0x403a)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100004038)
      (jcc_rel8_effect_step 0x100004038 3 0x4f) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100004038)
      (jcc_rel8_effect_exact 0x100004038 3 0x4f) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 3 then pcAt 0x4089 else pcAt 0x403a) = _; cases cond s 3 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x403a (h : CertCursor historyCode origin s 0x403a) :
    ∃ t, CertCursor historyCode origin t 0x403d ∧
      gpr t = setReg (gpr s) 0 ((dword s 12).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x403d
    (mov_r32_r32_rex_effect_step 0x10000403a 0x44 0xe0 (by decide) (by decide))
    (mov_r32_r32_rex_effect_exact 0x10000403a 0x44 0xe0 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem x403d (h : CertCursor historyCode origin s 0x403d) :
    ∃ t, CertCursor historyCode origin t 0x4040 ∧
      gpr t = gpr s ∧
      cond t 4 = (dword s 0 == dword s 12) := by
  obtain ⟨t,go,e⟩ := certExec h 0x4040
    (cmp_r32_r32_rex_effect_step 0x10000403d 0x44 0xe0 (by decide) (by decide))
    (cmp_r32_r32_rex_effect_exact 0x10000403d 0x44 0xe0 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 0) (dword s 12) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF]

theorem x4040 [DataModel σ] (h : CertCursor historyCode origin s 0x4040) :
    ∃ t, CertCursor historyCode origin t (if cond s 4 then 0x4048 else 0x4042) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 4 then 0x4048 else 0x4042)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100004040)
      (jcc_rel8_effect_step 0x100004040 4 0x6) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100004040)
      (jcc_rel8_effect_exact 0x100004040 4 0x6) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x4048 else pcAt 0x4042) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x4042 [DataModel σ] (h : Binary.Site historyCode s 0x4042)
    (w : DataWritable s (gpr s 3 + 0) 1) :
    ∃ t, PutBlock s t 0x4045 (gpr s 3 + 0) (44#8) ∧ CertStep s t := by
  obtain ⟨t,p⟩ := Decode.x4042 h w
  exact ⟨t,p,certRecord h
    (mov_m8_imm8_effect_step_data 0x100004042 (.base 3 .none) (by decide) (by decide) (by decide) 0x2c)
    (mov_m8_imm8_effect_exact_data 0x100004042 (.base 3 .none) (by decide) (by decide) (by decide) 0x2c)
    ⟨h.rip,w⟩ rfl rfl p.next (by rw [p.rip]; decide)⟩

theorem x4045 (h : CertCursor historyCode origin s 0x4045) :
    ∃ t, CertCursor historyCode origin t 0x4048 ∧
      gpr t = setReg (gpr s) 3 (gpr s 3 + 1) := by
  obtain ⟨t,go,e⟩ := certExec h 0x4048
    (inc_r64_effect_step 0x100004045 0x48 0xc3 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x100004045 0x48 0xc3 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 3) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 3,.flags,.rip]; simp; exact ne) rfl

theorem x4048 (h : CertCursor historyCode origin s 0x4048) :
    ∃ t, CertCursor historyCode origin t 0x404a ∧
      gpr t = setReg (gpr s) 0 ((dword s 0).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x404a
    (mov_r32_r32_effect_step 0x100004048 0xc0 (by decide))
    (mov_r32_r32_effect_exact 0x100004048 0xc0 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem x404a (h : CertCursor historyCode origin s 0x404a) :
    ∃ t, CertCursor historyCode origin t 0x404e ∧
      gpr t = setReg (gpr s) 14 ((gpr s 0 + (gpr s 0 <<< (2 : Nat)) + 0)) := by
  obtain ⟨t,go,e⟩ := certExec h 0x404e
    (lea_r64_effect_step 0x10000404a 0x4c (by decide) 6 (.sib 0 (some 0) 2 .none) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x10000404a 0x4c (by decide) 6 (.sib 0 (some 0) 2 .none) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 14) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 14,.rip]; simp; exact ne) rfl

theorem x404e [DataModel σ] (h : CertCursor historyCode origin s 0x404e) (rd : DataReadable s (gpr s 13 + (gpr s 14 <<< (2 : Nat)) + 0xc) 4) :
    ∃ t, CertCursor historyCode origin t 0x4053 ∧
      gpr t = setReg (gpr s) 6 ((memLoad s.external (gpr s 13 + (gpr s 14 <<< (2 : Nat)) + 0xc) 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x4053
    (mov_r32_m32_effect_step_data 0x10000404e 0x43 (by decide) 6 (.sib 13 (some 14) 2 (.d8 0xc)) (by decide) (by decide) (by decide))
    (mov_r32_m32_effect_exact_data 0x10000404e 0x43 (by decide) 6 (.sib 13 (some 14) 2 (.d8 0xc)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem x4053 [DataModel σ] (h : CertCursor historyCode origin s 0x4053) (rd : DataReadable s (gpr s 13 + (gpr s 14 <<< (2 : Nat)) + 0x10) 4) :
    ∃ t, CertCursor historyCode origin t 0x4058 ∧
      gpr t = setReg (gpr s) 15 ((memLoad s.external (gpr s 13 + (gpr s 14 <<< (2 : Nat)) + 0x10) 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x4058
    (mov_r32_m32_effect_step_data 0x100004053 0x47 (by decide) 7 (.sib 13 (some 14) 2 (.d8 0x10)) (by decide) (by decide) (by decide))
    (mov_r32_m32_effect_exact_data 0x100004053 0x47 (by decide) 7 (.sib 13 (some 14) 2 (.d8 0x10)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 15) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 15,.rip]; simp; exact ne) rfl

theorem x4058 (h : CertCursor historyCode origin s 0x4058) :
    ∃ t, CertCursor historyCode origin t 0x405b ∧
      gpr t = setReg (gpr s) 15 ((dword s 15 - dword s 6).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x405b
    (sub_r32_r32_rex_effect_step 0x100004058 0x41 0xf7 (by decide) (by decide))
    (sub_r32_r32_rex_effect_exact 0x100004058 0x41 0xf7 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 15) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 15,.flags,.rip]; simp; exact ne) rfl

theorem x405b (h : CertCursor historyCode origin s 0x405b) :
    ∃ t, CertCursor historyCode origin t 0x4062 ∧
      gpr t = setReg (gpr s) 0 (0x1009e7770) := by
  obtain ⟨t,go,e⟩ := certExec h 0x4062
    (lea_r64_effect_step 0x10000405b 0x48 (by decide) 0 (.rip 0x9e370e) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x10000405b 0x48 (by decide) 0 (.rip 0x9e370e) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem x4062 (h : CertCursor historyCode origin s 0x4062) :
    ∃ t, CertCursor historyCode origin t 0x4065 ∧
      gpr t = setReg (gpr s) 6 (gpr s 6 + gpr s 0) := by
  obtain ⟨t,go,e⟩ := certExec h 0x4065
    (add_r64_r64_effect_step 0x100004062 0x48 0xc6 (by decide) (by decide))
    (add_r64_r64_effect_exact 0x100004062 0x48 0xc6 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.flags,.rip]; simp; exact ne) rfl

theorem x4065 (h : CertCursor historyCode origin s 0x4065) :
    ∃ t, CertCursor historyCode origin t 0x4068 ∧
      gpr t = setReg (gpr s) 7 (gpr s 3) := by
  obtain ⟨t,go,e⟩ := certExec h 0x4068
    (mov_r64_r64_effect_step 0x100004065 0x48 0xdf (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100004065 0x48 0xdf (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem x4068 (h : CertCursor historyCode origin s 0x4068) :
    ∃ t, CertCursor historyCode origin t 0x406b ∧
      gpr t = setReg (gpr s) 2 (gpr s 15) := by
  obtain ⟨t,go,e⟩ := certExec h 0x406b
    (mov_r64_r64_effect_step 0x100004068 0x4c 0xfa (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100004068 0x4c 0xfa (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem x406b [DataModel σ] [StackModel σ] (h : Binary.Site historyCode s 0x406b)
    (w : DataWritable s (pushAddr s) 8) : ∃ t, Pushed s t 0x1f (pcAt 0x4070) ∧ CertStep s t :=
  Checked.direct h w 0x1f 0x4070 0xffffbfaf rfl rfl rfl rfl (by decide)

theorem x4070 (h : CertCursor historyCode origin s 0x4070) :
    ∃ t, CertCursor historyCode origin t 0x4073 ∧
      gpr t = setReg (gpr s) 3 (gpr s 3 + gpr s 15) := by
  obtain ⟨t,go,e⟩ := certExec h 0x4073
    (add_r64_r64_effect_step 0x100004070 0x4c 0xfb (by decide) (by decide))
    (add_r64_r64_effect_exact 0x100004070 0x4c 0xfb (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 3) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 3,.flags,.rip]; simp; exact ne) rfl

theorem x4073 [DataModel σ] (h : CertCursor historyCode origin s 0x4073) (rd : DataReadable s (gpr s 13 + (gpr s 14 <<< (2 : Nat)) + 0x4) 4) :
    ∃ t, CertCursor historyCode origin t 0x4078 ∧
      gpr t = setReg (gpr s) 0 ((memLoad s.external (gpr s 13 + (gpr s 14 <<< (2 : Nat)) + 0x4) 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x4078
    (mov_r32_m32_effect_step_data 0x100004073 0x43 (by decide) 0 (.sib 13 (some 14) 2 (.d8 0x4)) (by decide) (by decide) (by decide))
    (mov_r32_m32_effect_exact_data 0x100004073 0x43 (by decide) 0 (.sib 13 (some 14) 2 (.d8 0x4)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem x4078 [DataModel σ] (h : CertCursor historyCode origin s 0x4078) (rd : DataReadable s 0x100de7770 4) :
    ∃ t, CertCursor historyCode origin t 0x407e ∧
      gpr t = setReg (gpr s) 1 ((memLoad s.external 0x100de7770 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x407e
    (mov_r32_m32_low_effect_step_data 0x100004078 1 (.rip 0xde36f2) (by decide) (by decide) (by decide))
    (mov_r32_m32_low_effect_exact_data 0x100004078 1 (.rip 0xde36f2) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem x407e (h : CertCursor historyCode origin s 0x407e) :
    ∃ t, CertCursor historyCode origin t 0x4082 ∧
      gpr t = setReg (gpr s) 1 ((gpr s 1 + (gpr s 1 <<< (2 : Nat)) + 0)) := by
  obtain ⟨t,go,e⟩ := certExec h 0x4082
    (lea_r64_effect_step 0x10000407e 0x48 (by decide) 1 (.sib 1 (some 1) 2 .none) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x10000407e 0x48 (by decide) 1 (.sib 1 (some 1) 2 .none) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem x4082 [DataModel σ] (h : CertCursor historyCode origin s 0x4082) (rd : DataReadable s (gpr s 13 + (gpr s 1 <<< (2 : Nat)) + 0x4) 4) :
    ∃ t, CertCursor historyCode origin t 0x4087 ∧
      gpr t = gpr s ∧
      cond t 2 = decide ((dword s 0).toNat < (memLoad s.external (gpr s 13 + (gpr s 1 <<< (2 : Nat)) + 0x4) 32).toNat) := by
  obtain ⟨t,go,e⟩ := certExec h 0x4087
    (cmp_r32_m32_rex_effect_step_data 0x100004082 0x41 (by decide) 0 (.sib 13 (some 1) 2 (.d8 0x4)) (by decide) (by decide) (by decide))
    (cmp_r32_m32_rex_effect_exact_data 0x100004082 0x41 (by decide) 0 (.sib 13 (some 1) 2 (.d8 0x4)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 0) (memLoad s.external (gpr s 13 + (gpr s 1 <<< (2 : Nat)) + 0x4) 32) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_2,f,Refine.cmpSpec_CF]

theorem x4087 [DataModel σ] (h : CertCursor historyCode origin s 0x4087) :
    ∃ t, CertCursor historyCode origin t (if cond s 2 then 0x403d else 0x4089) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 2 then 0x403d else 0x4089)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100004087)
      (jcc_rel8_effect_step 0x100004087 2 0xb4) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100004087)
      (jcc_rel8_effect_exact 0x100004087 2 0xb4) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 2 then pcAt 0x403d else pcAt 0x4089) = _; cases cond s 2 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x4089 [DataModel σ] (h : CertCursor historyCode origin s 0x4089) (rd : DataReadable s 0x100de7774 4) :
    ∃ t, CertCursor historyCode origin t 0x4090 ∧
      gpr t = setReg (gpr s) 15 ((memLoad s.external 0x100de7774 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x4090
    (mov_r32_m32_effect_step_data 0x100004089 0x44 (by decide) 7 (.rip 0xde36e4) (by decide) (by decide) (by decide))
    (mov_r32_m32_effect_exact_data 0x100004089 0x44 (by decide) 7 (.rip 0xde36e4) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 15) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 15,.rip]; simp; exact ne) rfl

theorem x4090 (h : CertCursor historyCode origin s 0x4090) :
    ∃ t, CertCursor historyCode origin t 0x4093 ∧
      gpr t = setReg (gpr s) 0 ((dword s 15).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x4093
    (mov_r32_r32_rex_effect_step 0x100004090 0x44 0xf8 (by decide) (by decide))
    (mov_r32_r32_rex_effect_exact 0x100004090 0x44 0xf8 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem x4093 (h : CertCursor historyCode origin s 0x4093) :
    ∃ t, CertCursor historyCode origin t 0x4097 ∧
      gpr t = setReg (gpr s) 4 (gpr s 4 + 0x8) := by
  obtain ⟨t,go,e⟩ := certExec h 0x4097
    (add_r64_imm8_effect_step 0x100004093 0x48 0xc4 0x8 (by decide) (by decide) (by decide))
    (add_r64_imm8_effect_exact 0x100004093 0x48 0xc4 0x8 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 4) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 4,.flags,.rip]; simp; exact ne) rfl

open ToolsArgs (ReturnLayout SavedLayout slotSP)

variable {after : σ} {verdict : Word} [DataModel σ]

theorem historySave [StackModel σ] (layout : SavedLayout historyCode s) (start : Binary.Site historyCode s 0x3fbe) :
    ∃ t, Saving historyCode s t 0x3fcb 6 ∧ gpr t 5 = slotSP s 1 := by
  have p : Saving historyCode s s 0x3fbe 0 := Saving.start start
  obtain ⟨a,pa,_⟩ := Saving.pushSlot layout p (by decide) rfl 0x3fbf 1
    (push_r64_effect_step_data 0x100003fbe 0x55 (by decide))
    (push_r64_effect_exact_data 0x100003fbe 0x55 (by decide)) rfl rfl rfl
  obtain ⟨b,pb,gb⟩ := x3fbf (CertCursor.start pa.toSite)
  have p1 := pa.setBP pb gb
  obtain ⟨t2,p2,bp2⟩ := Saving.pushSlot layout p1 (by decide)
    (p1.keep _ (by decide) (by decide)) 0x3fc4 2
    (push_r64_rex_effect_step_data 0x100003fc2 0x41 0x57 (by decide) (by decide))
    (push_r64_rex_effect_exact_data 0x100003fc2 0x41 0x57 (by decide) (by decide)) rfl rfl rfl
  obtain ⟨t3,p3,bp3⟩ := Saving.pushSlot layout p2 (by decide)
    (p2.keep _ (by decide) (by decide)) 0x3fc6 2
    (push_r64_rex_effect_step_data 0x100003fc4 0x41 0x56 (by decide) (by decide))
    (push_r64_rex_effect_exact_data 0x100003fc4 0x41 0x56 (by decide) (by decide)) rfl rfl rfl
  obtain ⟨t4,p4,bp4⟩ := Saving.pushSlot layout p3 (by decide)
    (p3.keep _ (by decide) (by decide)) 0x3fc8 2
    (push_r64_rex_effect_step_data 0x100003fc6 0x41 0x55 (by decide) (by decide))
    (push_r64_rex_effect_exact_data 0x100003fc6 0x41 0x55 (by decide) (by decide)) rfl rfl rfl
  obtain ⟨t5,p5,bp5⟩ := Saving.pushSlot layout p4 (by decide)
    (p4.keep _ (by decide) (by decide)) 0x3fca 2
    (push_r64_rex_effect_step_data 0x100003fc8 0x41 0x54 (by decide) (by decide))
    (push_r64_rex_effect_exact_data 0x100003fc8 0x41 0x54 (by decide) (by decide)) rfl rfl rfl
  obtain ⟨t6,p6,bp6⟩ := Saving.pushSlot layout p5 (by decide)
    (p5.keep _ (by decide) (by decide)) 0x3fcb 1
    (push_r64_effect_step_data 0x100003fca 0x53 (by decide))
    (push_r64_effect_exact_data 0x100003fca 0x53 (by decide)) rfl rfl rfl
  refine ⟨t6,p6,?_⟩
  rw [bp6,bp5,bp4,bp3,bp2,gb]; exact pa.sp

theorem historyRestore [StackModel σ] (layout : ReturnLayout s after)
    (p6 : Exiting historyCode s t 0x4097 6 after verdict) (safe : SafeReturn (stackTop s)) :
    ∃ u, Back s u after verdict ∧ CertWalk s u := by
  obtain ⟨t5,p5⟩ := Exiting.popSlot layout p6 (by decide) 0x4098 1
    (pop_r64_effect_step_data 0x100004097 0x5b (by decide) (by decide))
    (pop_r64_effect_exact_data 0x100004097 0x5b (by decide)) rfl rfl rfl
  obtain ⟨t4,p4⟩ := Exiting.popSlot layout p5 (by decide) 0x409a 2
    (pop_r64_rex_effect_step_data 0x100004098 0x41 0x5c (by decide) (by decide) (by decide))
    (pop_r64_rex_effect_exact_data 0x100004098 0x41 0x5c (by decide) (by decide)) rfl rfl rfl
  obtain ⟨t3,p3⟩ := Exiting.popSlot layout p4 (by decide) 0x409c 2
    (pop_r64_rex_effect_step_data 0x10000409a 0x41 0x5d (by decide) (by decide) (by decide))
    (pop_r64_rex_effect_exact_data 0x10000409a 0x41 0x5d (by decide) (by decide)) rfl rfl rfl
  obtain ⟨t2,p2⟩ := Exiting.popSlot layout p3 (by decide) 0x409e 2
    (pop_r64_rex_effect_step_data 0x10000409c 0x41 0x5e (by decide) (by decide) (by decide))
    (pop_r64_rex_effect_exact_data 0x10000409c 0x41 0x5e (by decide) (by decide)) rfl rfl rfl
  obtain ⟨t1,p1⟩ := Exiting.popSlot layout p2 (by decide) 0x40a0 2
    (pop_r64_rex_effect_step_data 0x10000409e 0x41 0x5f (by decide) (by decide) (by decide))
    (pop_r64_rex_effect_exact_data 0x10000409e 0x41 0x5f (by decide) (by decide)) rfl rfl rfl
  obtain ⟨t0,p0⟩ := Exiting.popSlot layout p1 (by decide) 0x40a1 1
    (pop_r64_effect_step_data 0x1000040a0 0x5d (by decide) (by decide))
    (pop_r64_effect_exact_data 0x1000040a0 0x5d (by decide)) rfl rfl rfl
  exact Exiting.leave layout p0 rfl rfl safe

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked.History
