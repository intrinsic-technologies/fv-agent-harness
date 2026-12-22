import Harness.Proofs.HighResponseFrame
import Harness.Proofs.ProcessService.HighHistoryFrame

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

namespace JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked.Project
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open _root_.JobChannel.Harness
open Transport (CertCursor CertStep certExec)

variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u origin : X86.State σ}

theorem x3784 [DataModel σ] (h : Binary.Site rootCode s 0x3784)
    (w : DataWritable s (gpr s 5 + (-120#64)) 8) :
    ∃ t, Checked.PutBlock s t 0x3788 (gpr s 5 + (-120#64)) (gpr s 1) := by
  refine Checked.putBlock (n := 64) h 0x3788 w (gpr s 1)
    (mov_m64_r64_effect_step_data 0x100003784 0x48 (by decide) 1 (.base 5 (.d8 0x88)) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x100003784 0x48 (by decide) 1 (.base 5 (.d8 0x88)) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM64R64Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM64R64Effect]) rfl)

theorem x3788 [DataModel σ] (h : Binary.Site rootCode s 0x3788)
    (w : DataWritable s (gpr s 5 + (-104#64)) 8) :
    ∃ t, Checked.PutBlock s t 0x378c (gpr s 5 + (-104#64)) (gpr s 11) := by
  refine Checked.putBlock (n := 64) h 0x378c w (gpr s 11)
    (mov_m64_r64_effect_step_data 0x100003788 0x4c (by decide) 3 (.base 5 (.d8 0x98)) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x100003788 0x4c (by decide) 3 (.base 5 (.d8 0x98)) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM64R64Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM64R64Effect]) rfl)

theorem x378c (h : CertCursor rootCode origin s 0x378c) :
    ∃ t, CertCursor rootCode origin t 0x3793 ∧
      gpr t = setReg (gpr s) 6 ((gpr s 5 + (-480#64))) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3793
    (lea_r64_effect_step 0x10000378c 0x48 (by decide) 6 (.base 5 (.d32 0xfffffe20)) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x10000378c 0x48 (by decide) 6 (.base 5 (.d32 0xfffffe20)) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem x3793 (h : CertCursor rootCode origin s 0x3793) :
    ∃ t, CertCursor rootCode origin t 0x3798 ∧
      gpr t = setReg (gpr s) 7 (((0x1 : BitVec 32)).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3798
    (mov_r32_imm32_effect_step 0x100003793 0xbf (by decide) 0x1)
    (mov_r32_imm32_effect_exact 0x100003793 0xbf (by decide) 0x1)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem x3798 (h : CertCursor rootCode origin s 0x3798) :
    ∃ t, CertCursor rootCode origin t 0x379b ∧
      gpr t = setReg (gpr s) 12 (gpr s 10) := by
  obtain ⟨t,go,e⟩ := certExec h 0x379b
    (mov_r64_r64_effect_step 0x100003798 0x4d 0xd4 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100003798 0x4d 0xd4 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 12) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 12,.rip]; simp; exact ne) rfl

theorem x379b [DataModel σ] [StackModel σ] (h : Binary.Site rootCode s 0x379b)
    (w : DataWritable s (pushAddr s) 8) : ∃ t, Pushed s t 0x43fb (pcAt 0x37a0) ∧ CertStep s t :=
  Checked.direct h w 0x43fb 0x37a0 0xc5b rfl rfl rfl rfl (by decide)

theorem x37a0 (h : CertCursor rootCode origin s 0x37a0) :
    ∃ t, CertCursor rootCode origin t 0x37a2 ∧
      gpr t = setReg (gpr s) 0 ((dword s 0 - 0x1).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x37a2
    (dec_r32_effect_step 0x1000037a0 0xc8 (by decide) (by decide))
    (dec_r32_effect_exact 0x1000037a0 0xc8 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem x37a2 (h : CertCursor rootCode origin s 0x37a2) :
    ∃ t, CertCursor rootCode origin t 0x37a7 ∧
      gpr t = gpr s ∧
      cond t 7 = !decide ((dword s 0).toNat ≤ ((0x1fe : BitVec 32)).toNat) := by
  obtain ⟨t,go,e⟩ := certExec h 0x37a7
    (cmp_eax_imm32_effect_step 0x1000037a2 0x1fe)
    (cmp_eax_imm32_effect_exact 0x1000037a2 0x1fe)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 0) ((0x1fe : BitVec 32)) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_7,f,Refine.cmpSpec_CF,cmpSpec_ZF,Refine.toNat_lt_or_beq]

theorem x37a7 [DataModel σ] (h : CertCursor rootCode origin s 0x37a7) :
    ∃ t, CertCursor rootCode origin t (if cond s 7 then 0x3fa6 else 0x37ad) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 7 then 0x3fa6 else 0x37ad)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000037a7)
      (jcc_rel32_effect_step 0x1000037a7 7 0x7f9) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000037a7)
      (jcc_rel32_effect_exact 0x1000037a7 7 0x7f9) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 7 then pcAt 0x3fa6 else pcAt 0x37ad) = _; cases cond s 7 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x37ad (h : CertCursor rootCode origin s 0x37ad) :
    ∃ t, CertCursor rootCode origin t 0x37b0 ∧
      gpr t = setReg (gpr s) 1 (gpr s 12) := by
  obtain ⟨t,go,e⟩ := certExec h 0x37b0
    (mov_r64_r64_effect_step 0x1000037ad 0x4c 0xe1 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x1000037ad 0x4c 0xe1 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem x37b0 [DataModel σ] (h : CertCursor rootCode origin s 0x37b0) (rd : DataReadable s (gpr s 5 + (-480#64)) 4) :
    ∃ t, CertCursor rootCode origin t 0x37b6 ∧
      gpr t = setReg (gpr s) 0 ((memLoad s.external (gpr s 5 + (-480#64)) 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x37b6
    (mov_r32_m32_low_effect_step_data 0x1000037b0 0 (.base 5 (.d32 0xfffffe20)) (by decide) (by decide) (by decide))
    (mov_r32_m32_low_effect_exact_data 0x1000037b0 0 (.base 5 (.d32 0xfffffe20)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem x37b6 (h : CertCursor rootCode origin s 0x37b6) :
    ∃ t, CertCursor rootCode origin t 0x37ba ∧
      gpr t = setReg (gpr s) 0 ((gpr s 0 + (gpr s 0 <<< (2 : Nat)) + 0)) := by
  obtain ⟨t,go,e⟩ := certExec h 0x37ba
    (lea_r64_effect_step 0x1000037b6 0x48 (by decide) 0 (.sib 0 (some 0) 2 .none) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x1000037b6 0x48 (by decide) 0 (.sib 0 (some 0) 2 .none) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem x37ba [DataModel σ] (h : CertCursor rootCode origin s 0x37ba) (rd : DataReadable s (gpr s 12 + (gpr s 0 <<< (2 : Nat)) + 0) 4) :
    ∃ t, CertCursor rootCode origin t 0x37bf ∧
      gpr t = gpr s ∧
      cond t 5 = !(memLoad s.external (gpr s 12 + (gpr s 0 <<< (2 : Nat)) + 0) 32 == (0x3 : BitVec 32)) := by
  obtain ⟨t,go,e⟩ := certExec h 0x37bf
    (cmp_m32_imm8_rex_effect_step_data 0x1000037ba 0x41 (by decide) (.sib 12 (some 0) 2 .none) (by decide) (by decide) (by decide) 0x3)
    (cmp_m32_imm8_rex_effect_exact_data 0x1000037ba 0x41 (by decide) (.sib 12 (some 0) 2 .none) (by decide) (by decide) (by decide) 0x3)
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (memLoad s.external (gpr s 12 + (gpr s 0 <<< (2 : Nat)) + 0) 32) ((0x3 : BitVec 32)) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

theorem x37bf [DataModel σ] (h : CertCursor rootCode origin s 0x37bf) :
    ∃ t, CertCursor rootCode origin t (if cond s 5 then 0x3fa6 else 0x37c5) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 5 then 0x3fa6 else 0x37c5)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000037bf)
      (jcc_rel32_effect_step 0x1000037bf 5 0x7e1) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000037bf)
      (jcc_rel32_effect_exact 0x1000037bf 5 0x7e1) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0x3fa6 else pcAt 0x37c5) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x37c5 [DataModel σ] (h : CertCursor rootCode origin s 0x37c5) (rd : DataReadable s (gpr s 1 + (gpr s 0 <<< (2 : Nat)) + 0xc) 4) :
    ∃ t, CertCursor rootCode origin t 0x37c9 ∧
      gpr t = setReg (gpr s) 7 ((memLoad s.external (gpr s 1 + (gpr s 0 <<< (2 : Nat)) + 0xc) 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x37c9
    (mov_r32_m32_low_effect_step_data 0x1000037c5 7 (.sib 1 (some 0) 2 (.d8 0xc)) (by decide) (by decide) (by decide))
    (mov_r32_m32_low_effect_exact_data 0x1000037c5 7 (.sib 1 (some 0) 2 (.d8 0xc)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem x37c9 (h : CertCursor rootCode origin s 0x37c9) :
    ∃ t, CertCursor rootCode origin t 0x37d0 ∧
      gpr t = setReg (gpr s) 0 (0x1009e7770) := by
  obtain ⟨t,go,e⟩ := certExec h 0x37d0
    (lea_r64_effect_step 0x1000037c9 0x48 (by decide) 0 (.rip 0x9e3fa0) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x1000037c9 0x48 (by decide) 0 (.rip 0x9e3fa0) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem x37d0 (h : CertCursor rootCode origin s 0x37d0) :
    ∃ t, CertCursor rootCode origin t 0x37d3 ∧
      gpr t = setReg (gpr s) 7 (gpr s 7 + gpr s 0) := by
  obtain ⟨t,go,e⟩ := certExec h 0x37d3
    (add_r64_r64_effect_step 0x1000037d0 0x48 0xc7 (by decide) (by decide))
    (add_r64_r64_effect_exact 0x1000037d0 0x48 0xc7 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.flags,.rip]; simp; exact ne) rfl

theorem x37d3 (h : CertCursor rootCode origin s 0x37d3) :
    ∃ t, CertCursor rootCode origin t 0x37da ∧
      gpr t = setReg (gpr s) 6 (0x10002700c) := by
  obtain ⟨t,go,e⟩ := certExec h 0x37da
    (lea_r64_effect_step 0x1000037d3 0x48 (by decide) 6 (.rip 0x23832) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x1000037d3 0x48 (by decide) 6 (.rip 0x23832) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem x37da [DataModel σ] [StackModel σ] (h : Binary.Site rootCode s 0x37da)
    (w : DataWritable s (pushAddr s) 8) : ∃ t, Pushed s t 0xe0 (pcAt 0x37df) ∧ CertStep s t :=
  Checked.direct h w 0xe0 0x37df 0xffffc901 rfl rfl rfl rfl (by decide)

theorem x37df (h : CertCursor rootCode origin s 0x37df) :
    ∃ t, CertCursor rootCode origin t 0x37e1 ∧
      gpr t = gpr s ∧
      cond t 5 = !(dword s 0 == 0) := by
  obtain ⟨t,go,e⟩ := certExec h 0x37e1
    (test_r32_r32_effect_step 0x1000037df 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x1000037df 0xc0 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((dword s 0 &&& dword s 0) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_5,f,BitVec.and_self]

theorem x37e1 [DataModel σ] (h : CertCursor rootCode origin s 0x37e1) :
    ∃ t, CertCursor rootCode origin t (if cond s 5 then 0x3fa6 else 0x37e7) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 5 then 0x3fa6 else 0x37e7)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000037e1)
      (jcc_rel32_effect_step 0x1000037e1 5 0x7bf) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000037e1)
      (jcc_rel32_effect_exact 0x1000037e1 5 0x7bf) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0x3fa6 else pcAt 0x37e7) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x37e7 (h : CertCursor rootCode origin s 0x37e7) :
    ∃ t, CertCursor rootCode origin t 0x37ea ∧
      gpr t = setReg (gpr s) 1 (gpr s 12) := by
  obtain ⟨t,go,e⟩ := certExec h 0x37ea
    (mov_r64_r64_effect_step 0x1000037e7 0x4c 0xe1 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x1000037e7 0x4c 0xe1 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem x37ea [DataModel σ] (h : CertCursor rootCode origin s 0x37ea) (rd : DataReadable s (gpr s 5 + (-476#64)) 4) :
    ∃ t, CertCursor rootCode origin t 0x37f0 ∧
      gpr t = setReg (gpr s) 0 ((memLoad s.external (gpr s 5 + (-476#64)) 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x37f0
    (mov_r32_m32_low_effect_step_data 0x1000037ea 0 (.base 5 (.d32 0xfffffe24)) (by decide) (by decide) (by decide))
    (mov_r32_m32_low_effect_exact_data 0x1000037ea 0 (.base 5 (.d32 0xfffffe24)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem x37f0 (h : CertCursor rootCode origin s 0x37f0) :
    ∃ t, CertCursor rootCode origin t 0x37f4 ∧
      gpr t = setReg (gpr s) 0 ((gpr s 0 + (gpr s 0 <<< (2 : Nat)) + 0)) := by
  obtain ⟨t,go,e⟩ := certExec h 0x37f4
    (lea_r64_effect_step 0x1000037f0 0x48 (by decide) 0 (.sib 0 (some 0) 2 .none) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x1000037f0 0x48 (by decide) 0 (.sib 0 (some 0) 2 .none) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem x37f4 [DataModel σ] (h : CertCursor rootCode origin s 0x37f4) (rd : DataReadable s (gpr s 12 + (gpr s 0 <<< (2 : Nat)) + 0) 4) :
    ∃ t, CertCursor rootCode origin t 0x37f9 ∧
      gpr t = gpr s ∧
      cond t 5 = !(memLoad s.external (gpr s 12 + (gpr s 0 <<< (2 : Nat)) + 0) 32 == (0x2 : BitVec 32)) := by
  obtain ⟨t,go,e⟩ := certExec h 0x37f9
    (cmp_m32_imm8_rex_effect_step_data 0x1000037f4 0x41 (by decide) (.sib 12 (some 0) 2 .none) (by decide) (by decide) (by decide) 0x2)
    (cmp_m32_imm8_rex_effect_exact_data 0x1000037f4 0x41 (by decide) (.sib 12 (some 0) 2 .none) (by decide) (by decide) (by decide) 0x2)
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (memLoad s.external (gpr s 12 + (gpr s 0 <<< (2 : Nat)) + 0) 32) ((0x2 : BitVec 32)) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

theorem x37f9 [DataModel σ] (h : CertCursor rootCode origin s 0x37f9) :
    ∃ t, CertCursor rootCode origin t (if cond s 5 then 0x3fa6 else 0x37ff) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 5 then 0x3fa6 else 0x37ff)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000037f9)
      (jcc_rel32_effect_step 0x1000037f9 5 0x7a7) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000037f9)
      (jcc_rel32_effect_exact 0x1000037f9 5 0x7a7) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0x3fa6 else pcAt 0x37ff) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x37ff [DataModel σ] (h : CertCursor rootCode origin s 0x37ff) (rd : DataReadable s (gpr s 5 + (-472#64)) 4) :
    ∃ t, CertCursor rootCode origin t 0x3805 ∧
      gpr t = setReg (gpr s) 0 ((memLoad s.external (gpr s 5 + (-472#64)) 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3805
    (mov_r32_m32_low_effect_step_data 0x1000037ff 0 (.base 5 (.d32 0xfffffe28)) (by decide) (by decide) (by decide))
    (mov_r32_m32_low_effect_exact_data 0x1000037ff 0 (.base 5 (.d32 0xfffffe28)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem x3805 (h : CertCursor rootCode origin s 0x3805) :
    ∃ t, CertCursor rootCode origin t 0x3808 ∧
      gpr t = gpr s ∧
      cond t 4 = (gpr s 0 == 0) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3808
    (test_r64_r64_effect_step 0x100003805 0x48 0xc0 (by decide) (by decide))
    (test_r64_r64_effect_exact 0x100003805 0x48 0xc0 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((gpr s 0 &&& gpr s 0) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,f,BitVec.and_self]

theorem x3808 [DataModel σ] (h : CertCursor rootCode origin s 0x3808) :
    ∃ t, CertCursor rootCode origin t (if cond s 4 then 0x3818 else 0x380a) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 4 then 0x3818 else 0x380a)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100003808)
      (jcc_rel8_effect_step 0x100003808 4 0xe) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100003808)
      (jcc_rel8_effect_exact 0x100003808 4 0xe) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x3818 else pcAt 0x380a) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x380a (h : CertCursor rootCode origin s 0x380a) :
    ∃ t, CertCursor rootCode origin t 0x380e ∧
      gpr t = setReg (gpr s) 0 ((gpr s 0 + (gpr s 0 <<< (2 : Nat)) + 0)) := by
  obtain ⟨t,go,e⟩ := certExec h 0x380e
    (lea_r64_effect_step 0x10000380a 0x48 (by decide) 0 (.sib 0 (some 0) 2 .none) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x10000380a 0x48 (by decide) 0 (.sib 0 (some 0) 2 .none) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem x380e [DataModel σ] (h : CertCursor rootCode origin s 0x380e) (rd : DataReadable s (gpr s 1 + (gpr s 0 <<< (2 : Nat)) + 0) 4) :
    ∃ t, CertCursor rootCode origin t 0x3812 ∧
      gpr t = gpr s ∧
      cond t 5 = !(memLoad s.external (gpr s 1 + (gpr s 0 <<< (2 : Nat)) + 0) 32 == (0x4 : BitVec 32)) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3812
    (cmp_m32_imm8_effect_step_data 0x10000380e (.sib 1 (some 0) 2 .none) (by decide) (by decide) (by decide) 0x4)
    (cmp_m32_imm8_effect_exact_data 0x10000380e (.sib 1 (some 0) 2 .none) (by decide) (by decide) (by decide) 0x4)
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (memLoad s.external (gpr s 1 + (gpr s 0 <<< (2 : Nat)) + 0) 32) ((0x4 : BitVec 32)) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

theorem x3812 [DataModel σ] (h : CertCursor rootCode origin s 0x3812) :
    ∃ t, CertCursor rootCode origin t (if cond s 5 then 0x3fa6 else 0x3818) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 5 then 0x3fa6 else 0x3818)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100003812)
      (jcc_rel32_effect_step 0x100003812 5 0x78e) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100003812)
      (jcc_rel32_effect_exact 0x100003812 5 0x78e) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0x3fa6 else pcAt 0x3818) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x3818 [DataModel σ] (h : CertCursor rootCode origin s 0x3818) (rd : DataReadable s (gpr s 5 + (-468#64)) 4) :
    ∃ t, CertCursor rootCode origin t 0x381e ∧
      gpr t = setReg (gpr s) 0 ((memLoad s.external (gpr s 5 + (-468#64)) 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x381e
    (mov_r32_m32_low_effect_step_data 0x100003818 0 (.base 5 (.d32 0xfffffe2c)) (by decide) (by decide) (by decide))
    (mov_r32_m32_low_effect_exact_data 0x100003818 0 (.base 5 (.d32 0xfffffe2c)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem x381e (h : CertCursor rootCode origin s 0x381e) :
    ∃ t, CertCursor rootCode origin t 0x3821 ∧
      gpr t = gpr s ∧
      cond t 4 = (gpr s 0 == 0) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3821
    (test_r64_r64_effect_step 0x10000381e 0x48 0xc0 (by decide) (by decide))
    (test_r64_r64_effect_exact 0x10000381e 0x48 0xc0 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((gpr s 0 &&& gpr s 0) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,f,BitVec.and_self]

theorem x3821 [DataModel σ] (h : CertCursor rootCode origin s 0x3821) :
    ∃ t, CertCursor rootCode origin t (if cond s 4 then 0x3831 else 0x3823) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 4 then 0x3831 else 0x3823)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100003821)
      (jcc_rel8_effect_step 0x100003821 4 0xe) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100003821)
      (jcc_rel8_effect_exact 0x100003821 4 0xe) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x3831 else pcAt 0x3823) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x3823 (h : CertCursor rootCode origin s 0x3823) :
    ∃ t, CertCursor rootCode origin t 0x3827 ∧
      gpr t = setReg (gpr s) 0 ((gpr s 0 + (gpr s 0 <<< (2 : Nat)) + 0)) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3827
    (lea_r64_effect_step 0x100003823 0x48 (by decide) 0 (.sib 0 (some 0) 2 .none) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100003823 0x48 (by decide) 0 (.sib 0 (some 0) 2 .none) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem x3827 [DataModel σ] (h : CertCursor rootCode origin s 0x3827) (rd : DataReadable s (gpr s 1 + (gpr s 0 <<< (2 : Nat)) + 0) 4) :
    ∃ t, CertCursor rootCode origin t 0x382b ∧
      gpr t = gpr s ∧
      cond t 5 = !(memLoad s.external (gpr s 1 + (gpr s 0 <<< (2 : Nat)) + 0) 32 == (0x4 : BitVec 32)) := by
  obtain ⟨t,go,e⟩ := certExec h 0x382b
    (cmp_m32_imm8_effect_step_data 0x100003827 (.sib 1 (some 0) 2 .none) (by decide) (by decide) (by decide) 0x4)
    (cmp_m32_imm8_effect_exact_data 0x100003827 (.sib 1 (some 0) 2 .none) (by decide) (by decide) (by decide) 0x4)
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (memLoad s.external (gpr s 1 + (gpr s 0 <<< (2 : Nat)) + 0) 32) ((0x4 : BitVec 32)) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

theorem x382b [DataModel σ] (h : CertCursor rootCode origin s 0x382b) :
    ∃ t, CertCursor rootCode origin t (if cond s 5 then 0x3fa6 else 0x3831) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 5 then 0x3fa6 else 0x3831)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000382b)
      (jcc_rel32_effect_step 0x10000382b 5 0x775) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000382b)
      (jcc_rel32_effect_exact 0x10000382b 5 0x775) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0x3fa6 else pcAt 0x3831) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x3831 [DataModel σ] (h : CertCursor rootCode origin s 0x3831) (rd : DataReadable s (gpr s 5 + (-464#64)) 4) :
    ∃ t, CertCursor rootCode origin t 0x3837 ∧
      gpr t = setReg (gpr s) 0 ((memLoad s.external (gpr s 5 + (-464#64)) 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3837
    (mov_r32_m32_low_effect_step_data 0x100003831 0 (.base 5 (.d32 0xfffffe30)) (by decide) (by decide) (by decide))
    (mov_r32_m32_low_effect_exact_data 0x100003831 0 (.base 5 (.d32 0xfffffe30)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem x3837 (h : CertCursor rootCode origin s 0x3837) :
    ∃ t, CertCursor rootCode origin t 0x383a ∧
      gpr t = gpr s ∧
      cond t 4 = (gpr s 0 == 0) := by
  obtain ⟨t,go,e⟩ := certExec h 0x383a
    (test_r64_r64_effect_step 0x100003837 0x48 0xc0 (by decide) (by decide))
    (test_r64_r64_effect_exact 0x100003837 0x48 0xc0 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((gpr s 0 &&& gpr s 0) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,f,BitVec.and_self]

theorem x383a [DataModel σ] (h : CertCursor rootCode origin s 0x383a) :
    ∃ t, CertCursor rootCode origin t (if cond s 4 then 0x386c else 0x383c) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 4 then 0x386c else 0x383c)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000383a)
      (jcc_rel8_effect_step 0x10000383a 4 0x30) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000383a)
      (jcc_rel8_effect_exact 0x10000383a 4 0x30) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x386c else pcAt 0x383c) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x383c (h : CertCursor rootCode origin s 0x383c) :
    ∃ t, CertCursor rootCode origin t 0x3840 ∧
      gpr t = setReg (gpr s) 0 ((gpr s 0 + (gpr s 0 <<< (2 : Nat)) + 0)) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3840
    (lea_r64_effect_step 0x10000383c 0x48 (by decide) 0 (.sib 0 (some 0) 2 .none) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x10000383c 0x48 (by decide) 0 (.sib 0 (some 0) 2 .none) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem x3840 [DataModel σ] (h : CertCursor rootCode origin s 0x3840) (rd : DataReadable s (gpr s 1 + (gpr s 0 <<< (2 : Nat)) + 0) 4) :
    ∃ t, CertCursor rootCode origin t 0x3844 ∧
      gpr t = gpr s ∧
      cond t 5 = !(memLoad s.external (gpr s 1 + (gpr s 0 <<< (2 : Nat)) + 0) 32 == (0x3 : BitVec 32)) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3844
    (cmp_m32_imm8_effect_step_data 0x100003840 (.sib 1 (some 0) 2 .none) (by decide) (by decide) (by decide) 0x3)
    (cmp_m32_imm8_effect_exact_data 0x100003840 (.sib 1 (some 0) 2 .none) (by decide) (by decide) (by decide) 0x3)
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (memLoad s.external (gpr s 1 + (gpr s 0 <<< (2 : Nat)) + 0) 32) ((0x3 : BitVec 32)) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

theorem x3844 [DataModel σ] (h : CertCursor rootCode origin s 0x3844) :
    ∃ t, CertCursor rootCode origin t (if cond s 5 then 0x3fa6 else 0x384a) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 5 then 0x3fa6 else 0x384a)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100003844)
      (jcc_rel32_effect_step 0x100003844 5 0x75c) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100003844)
      (jcc_rel32_effect_exact 0x100003844 5 0x75c) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0x3fa6 else pcAt 0x384a) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x384a [DataModel σ] (h : CertCursor rootCode origin s 0x384a) (rd : DataReadable s (gpr s 1 + (gpr s 0 <<< (2 : Nat)) + 0xc) 4) :
    ∃ t, CertCursor rootCode origin t 0x384e ∧
      gpr t = setReg (gpr s) 7 ((memLoad s.external (gpr s 1 + (gpr s 0 <<< (2 : Nat)) + 0xc) 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x384e
    (mov_r32_m32_low_effect_step_data 0x10000384a 7 (.sib 1 (some 0) 2 (.d8 0xc)) (by decide) (by decide) (by decide))
    (mov_r32_m32_low_effect_exact_data 0x10000384a 7 (.sib 1 (some 0) 2 (.d8 0xc)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem x384e (h : CertCursor rootCode origin s 0x384e) :
    ∃ t, CertCursor rootCode origin t 0x3855 ∧
      gpr t = setReg (gpr s) 0 (0x1009e7770) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3855
    (lea_r64_effect_step 0x10000384e 0x48 (by decide) 0 (.rip 0x9e3f1b) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x10000384e 0x48 (by decide) 0 (.rip 0x9e3f1b) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem x3855 (h : CertCursor rootCode origin s 0x3855) :
    ∃ t, CertCursor rootCode origin t 0x3858 ∧
      gpr t = setReg (gpr s) 7 (gpr s 7 + gpr s 0) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3858
    (add_r64_r64_effect_step 0x100003855 0x48 0xc7 (by decide) (by decide))
    (add_r64_r64_effect_exact 0x100003855 0x48 0xc7 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.flags,.rip]; simp; exact ne) rfl

theorem x3858 (h : CertCursor rootCode origin s 0x3858) :
    ∃ t, CertCursor rootCode origin t 0x385f ∧
      gpr t = setReg (gpr s) 6 (0x1000274cb) := by
  obtain ⟨t,go,e⟩ := certExec h 0x385f
    (lea_r64_effect_step 0x100003858 0x48 (by decide) 6 (.rip 0x23c6c) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100003858 0x48 (by decide) 6 (.rip 0x23c6c) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem x385f [DataModel σ] [StackModel σ] (h : Binary.Site rootCode s 0x385f)
    (w : DataWritable s (pushAddr s) 8) : ∃ t, Pushed s t 0xe0 (pcAt 0x3864) ∧ CertStep s t :=
  Checked.direct h w 0xe0 0x3864 0xffffc87c rfl rfl rfl rfl (by decide)

theorem x3864 (h : CertCursor rootCode origin s 0x3864) :
    ∃ t, CertCursor rootCode origin t 0x3866 ∧
      gpr t = gpr s ∧
      cond t 5 = !(dword s 0 == 0) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3866
    (test_r32_r32_effect_step 0x100003864 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x100003864 0xc0 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((dword s 0 &&& dword s 0) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_5,f,BitVec.and_self]

theorem x3866 [DataModel σ] (h : CertCursor rootCode origin s 0x3866) :
    ∃ t, CertCursor rootCode origin t (if cond s 5 then 0x3fa6 else 0x386c) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 5 then 0x3fa6 else 0x386c)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100003866)
      (jcc_rel32_effect_step 0x100003866 5 0x73a) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100003866)
      (jcc_rel32_effect_exact 0x100003866 5 0x73a) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0x3fa6 else pcAt 0x386c) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked.Project
