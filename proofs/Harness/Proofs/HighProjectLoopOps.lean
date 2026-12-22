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

theorem x3936 [DataModel σ] (h : Binary.Site rootCode s 0x3936)
    (w : DataWritable s (gpr s 5 + (-112#64)) 8) :
    ∃ t, Checked.PutBlock s t 0x393a (gpr s 5 + (-112#64)) (gpr s 14) := by
  refine Checked.putBlock (n := 64) h 0x393a w (gpr s 14)
    (mov_m64_r64_effect_step_data 0x100003936 0x4c (by decide) 6 (.base 5 (.d8 0x90)) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x100003936 0x4c (by decide) 6 (.base 5 (.d8 0x90)) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM64R64Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM64R64Effect]) rfl)

theorem x393a [DataModel σ] (h : CertCursor rootCode origin s 0x393a) (rd : DataReadable s (gpr s 5 + (-476#64)) 4) :
    ∃ t, CertCursor rootCode origin t 0x3940 ∧
      gpr t = setReg (gpr s) 0 ((memLoad s.external (gpr s 5 + (-476#64)) 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3940
    (mov_r32_m32_low_effect_step_data 0x10000393a 0 (.base 5 (.d32 0xfffffe24)) (by decide) (by decide) (by decide))
    (mov_r32_m32_low_effect_exact_data 0x10000393a 0 (.base 5 (.d32 0xfffffe24)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem x3940 [DataModel σ] (h : Binary.Site rootCode s 0x3940)
    (w : DataWritable s (gpr s 5 + (-64#64)) 8) :
    ∃ t, Checked.PutBlock s t 0x3944 (gpr s 5 + (-64#64)) (gpr s 0) := by
  refine Checked.putBlock (n := 64) h 0x3944 w (gpr s 0)
    (mov_m64_r64_effect_step_data 0x100003940 0x48 (by decide) 0 (.base 5 (.d8 0xc0)) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x100003940 0x48 (by decide) 0 (.base 5 (.d8 0xc0)) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM64R64Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM64R64Effect]) rfl)

theorem x3944 (h : CertCursor rootCode origin s 0x3944) :
    ∃ t, CertCursor rootCode origin t 0x3947 ∧
      gpr t = gpr s ∧
      cond t 4 = (gpr s 0 == 0) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3947
    (test_r64_r64_effect_step 0x100003944 0x48 0xc0 (by decide) (by decide))
    (test_r64_r64_effect_exact 0x100003944 0x48 0xc0 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((gpr s 0 &&& gpr s 0) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,f,BitVec.and_self]

theorem x3947 [DataModel σ] (h : CertCursor rootCode origin s 0x3947) :
    ∃ t, CertCursor rootCode origin t (if cond s 4 then 0x3fa6 else 0x394d) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 4 then 0x3fa6 else 0x394d)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100003947)
      (jcc_rel32_effect_step 0x100003947 4 0x659) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100003947)
      (jcc_rel32_effect_exact 0x100003947 4 0x659) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x3fa6 else pcAt 0x394d) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x394d (h : CertCursor rootCode origin s 0x394d) :
    ∃ t, CertCursor rootCode origin t 0x3954 ∧
      gpr t = setReg (gpr s) 13 ((gpr s 5 + (-480#64))) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3954
    (lea_r64_effect_step 0x10000394d 0x4c (by decide) 5 (.base 5 (.d32 0xfffffe20)) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x10000394d 0x4c (by decide) 5 (.base 5 (.d32 0xfffffe20)) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 13) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 13,.rip]; simp; exact ne) rfl

theorem x3954 (h : CertCursor rootCode origin s 0x3954) :
    ∃ t, CertCursor rootCode origin t 0x3957 ∧
      gpr t = setReg (gpr s) 15 ((dword s 15 ^^^ dword s 15).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3957
    (xor_r32_r32_rex_effect_step 0x100003954 0x45 0xff (by decide) (by decide))
    (xor_r32_r32_rex_effect_exact 0x100003954 0x45 0xff (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 15) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 15,.flags,.rip]; simp; exact ne) rfl

theorem x3957 (h : CertCursor rootCode origin s 0x3957) :
    ∃ t, CertCursor rootCode origin t 0x395c ∧
      gpr t = setReg (gpr s) 2 (((0xa8 : BitVec 32)).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x395c
    (mov_r32_imm32_effect_step 0x100003957 0xba (by decide) 0xa8)
    (mov_r32_imm32_effect_exact 0x100003957 0xba (by decide) 0xa8)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem x395c (h : CertCursor rootCode origin s 0x395c) :
    ∃ t, CertCursor rootCode origin t 0x395f ∧
      gpr t = setReg (gpr s) 7 (gpr s 13) := by
  obtain ⟨t,go,e⟩ := certExec h 0x395f
    (mov_r64_r64_effect_step 0x10000395c 0x4c 0xef (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x10000395c 0x4c 0xef (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem x395f (h : CertCursor rootCode origin s 0x395f) :
    ∃ t, CertCursor rootCode origin t 0x3961 ∧
      gpr t = setReg (gpr s) 6 ((dword s 6 ^^^ dword s 6).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3961
    (xor_r32_r32_effect_step 0x10000395f 0xf6 (by decide))
    (xor_r32_r32_effect_exact 0x10000395f 0xf6 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.flags,.rip]; simp; exact ne) rfl

theorem x3961 [DataModel σ] [StackModel σ] (h : Binary.Site rootCode s 0x3961)
    (w : DataWritable s (pushAddr s) 8) : ∃ t, Pushed s t 0x82 (pcAt 0x3966) ∧ CertStep s t :=
  Checked.direct h w 0x82 0x3966 0xffffc71c rfl rfl rfl rfl (by decide)

theorem x3966 [DataModel σ] (h : Binary.Site rootCode s 0x3966)
    (w : DataWritable s (gpr s 13 + 0x4) 4) :
    ∃ t, Checked.PutBlock s t 0x396e (gpr s 13 + 0x4) (0x1#32) := by
  refine Checked.putBlock (n := 32) h 0x396e w (0x1#32)
    (mov_m32_imm32_rex_effect_step_data 0x100003966 0x41 (by decide) (.base 13 (.d8 0x4)) (by decide) (by decide) (by decide) 0x1)
    (mov_m32_imm32_rex_effect_exact_data 0x100003966 0x41 (by decide) (.base 13 (.d8 0x4)) (by decide) (by decide) (by decide) 0x1)
    ⟨h.rip,w⟩ rfl rfl (by rw [movM32Imm32Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM32Imm32Effect]) rfl)

theorem x396e [DataModel σ] (h : CertCursor rootCode origin s 0x396e) (rd : DataReadable s (gpr s 5 + (-64#64)) 8) :
    ∃ t, CertCursor rootCode origin t 0x3972 ∧
      gpr t = setReg (gpr s) 0 (memLoad s.external (gpr s 5 + (-64#64)) 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3972
    (mov_r64_m64_effect_step_data 0x10000396e 0x48 (by decide) 0 (.base 5 (.d8 0xc0)) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x10000396e 0x48 (by decide) 0 (.base 5 (.d8 0xc0)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem x3972 (h : CertCursor rootCode origin s 0x3972) :
    ∃ t, CertCursor rootCode origin t 0x3975 ∧
      gpr t = setReg (gpr s) 1 (((gpr s 0 + 0x1).setWidth 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3975
    (lea_r32_effect_step 0x100003972 1 (.base 0 (.d8 0x1)) (by decide) (by decide) (by decide))
    (lea_r32_effect_exact 0x100003972 1 (.base 0 (.d8 0x1)) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem x3975 (h : CertCursor rootCode origin s 0x3975) :
    ∃ t, CertCursor rootCode origin t 0x3979 ∧
      gpr t = setReg (gpr s) 0 ((gpr s 0 + (gpr s 0 <<< (2 : Nat)) + 0)) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3979
    (lea_r64_effect_step 0x100003975 0x48 (by decide) 0 (.sib 0 (some 0) 2 .none) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100003975 0x48 (by decide) 0 (.sib 0 (some 0) 2 .none) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem x3979 [DataModel σ] (h : Binary.Site rootCode s 0x3979)
    (w : DataWritable s (gpr s 5 + (-48#64)) 4) :
    ∃ t, Checked.PutBlock s t 0x397c (gpr s 5 + (-48#64)) (dword s 1) := by
  refine Checked.putBlock (n := 32) h 0x397c w (dword s 1)
    (mov_m32_r32_low_effect_step_data 0x100003979 1 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))
    (mov_m32_r32_low_effect_exact_data 0x100003979 1 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM32R32LowEffect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM32R32LowEffect]) rfl)

theorem x397c [DataModel σ] (h : CertCursor rootCode origin s 0x397c) (rd : DataReadable s (gpr s 12 + (gpr s 0 <<< (2 : Nat)) + 0x4) 4) :
    ∃ t, CertCursor rootCode origin t 0x3981 ∧
      gpr t = gpr s ∧
      cond t 3 = !decide ((dword s 1).toNat < (memLoad s.external (gpr s 12 + (gpr s 0 <<< (2 : Nat)) + 0x4) 32).toNat) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3981
    (cmp_r32_m32_rex_effect_step_data 0x10000397c 0x41 (by decide) 1 (.sib 12 (some 0) 2 (.d8 0x4)) (by decide) (by decide) (by decide))
    (cmp_r32_m32_rex_effect_exact_data 0x10000397c 0x41 (by decide) 1 (.sib 12 (some 0) 2 (.d8 0x4)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 1) (memLoad s.external (gpr s 12 + (gpr s 0 <<< (2 : Nat)) + 0x4) 32) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_3,f,Refine.cmpSpec_CF]

theorem x3981 [DataModel σ] (h : CertCursor rootCode origin s 0x3981) :
    ∃ t, CertCursor rootCode origin t (if cond s 3 then 0x3fa9 else 0x3987) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 3 then 0x3fa9 else 0x3987)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100003981)
      (jcc_rel32_effect_step 0x100003981 3 0x622) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100003981)
      (jcc_rel32_effect_exact 0x100003981 3 0x622) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 3 then pcAt 0x3fa9 else pcAt 0x3987) = _; cases cond s 3 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x3987 (h : CertCursor rootCode origin s 0x3987) :
    ∃ t, CertCursor rootCode origin t 0x398b ∧
      gpr t = setReg (gpr s) 0 ((gpr s 12 + (gpr s 0 <<< (2 : Nat)) + 0)) := by
  obtain ⟨t,go,e⟩ := certExec h 0x398b
    (lea_r64_effect_step 0x100003987 0x49 (by decide) 0 (.sib 12 (some 0) 2 .none) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100003987 0x49 (by decide) 0 (.sib 12 (some 0) 2 .none) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem x398b (h : CertCursor rootCode origin s 0x398b) :
    ∃ t, CertCursor rootCode origin t 0x398f ∧
      gpr t = setReg (gpr s) 0 (gpr s 0 + 0x4) := by
  obtain ⟨t,go,e⟩ := certExec h 0x398f
    (add_r64_imm8_effect_step 0x10000398b 0x48 0xc0 0x4 (by decide) (by decide) (by decide))
    (add_r64_imm8_effect_exact 0x10000398b 0x48 0xc0 0x4 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem x398f [DataModel σ] (h : Binary.Site rootCode s 0x398f)
    (w : DataWritable s (gpr s 5 + (-144#64)) 8) :
    ∃ t, Checked.PutBlock s t 0x3996 (gpr s 5 + (-144#64)) (gpr s 0) := by
  refine Checked.putBlock (n := 64) h 0x3996 w (gpr s 0)
    (mov_m64_r64_effect_step_data 0x10000398f 0x48 (by decide) 0 (.base 5 (.d32 0xffffff70)) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x10000398f 0x48 (by decide) 0 (.base 5 (.d32 0xffffff70)) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM64R64Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM64R64Effect]) rfl)

theorem x3996 (h : CertCursor rootCode origin s 0x3996) :
    ∃ t, CertCursor rootCode origin t 0x3999 ∧
      gpr t = setReg (gpr s) 15 ((dword s 15 ^^^ dword s 15).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3999
    (xor_r32_r32_rex_effect_step 0x100003996 0x45 0xff (by decide) (by decide))
    (xor_r32_r32_rex_effect_exact 0x100003996 0x45 0xff (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 15) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 15,.flags,.rip]; simp; exact ne) rfl

theorem x3999 [DataModel σ] (h : Binary.Site rootCode s 0x3999)
    (w : DataWritable s (gpr s 5 + (-56#64)) 4) :
    ∃ t, Checked.PutBlock s t 0x39a0 (gpr s 5 + (-56#64)) (0x0#32) := by
  refine Checked.putBlock (n := 32) h 0x39a0 w (0x0#32)
    (mov_m32_imm32_effect_step_data 0x100003999 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide) 0x0)
    (mov_m32_imm32_effect_exact_data 0x100003999 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide) 0x0)
    ⟨h.rip,w⟩ rfl rfl (by rw [movM32Imm32Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM32Imm32Effect]) rfl)

theorem x39a0 (h : CertCursor rootCode origin s 0x39a0) :
    ∃ t, CertCursor rootCode origin t 0x39a2 ∧
      gpr t = setReg (gpr s) 0 ((dword s 0 ^^^ dword s 0).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x39a2
    (xor_r32_r32_effect_step 0x1000039a0 0xc0 (by decide))
    (xor_r32_r32_effect_exact 0x1000039a0 0xc0 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem x39a2 [DataModel σ] (h : Binary.Site itemCode s 0x39a2)
    (w : DataWritable s (gpr s 5 + (-72#64)) 8) :
    ∃ t, Checked.PutBlock s t 0x39a6 (gpr s 5 + (-72#64)) (gpr s 0) := by
  refine Checked.putBlock (n := 64) h 0x39a6 w (gpr s 0)
    (mov_m64_r64_effect_step_data 0x1000039a2 0x48 (by decide) 0 (.base 5 (.d8 0xb8)) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x1000039a2 0x48 (by decide) 0 (.base 5 (.d8 0xb8)) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM64R64Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM64R64Effect]) rfl)

theorem x39a6 [DataModel σ] (h : CertCursor itemCode origin s 0x39a6) (rd : DataReadable s (gpr s 5 + (-72#64)) 4) :
    ∃ t, CertCursor itemCode origin t 0x39ad ∧
      gpr t = gpr s ∧
      cond t 4 = (memLoad s.external (gpr s 5 + (-72#64)) 32 == (0x80 : BitVec 32)) := by
  obtain ⟨t,go,e⟩ := certExec h 0x39ad
    (cmp_m32_imm32_effect_step_data 0x1000039a6 (.base 5 (.d8 0xb8)) (by decide) (by decide) (by decide) 0x80)
    (cmp_m32_imm32_effect_exact_data 0x1000039a6 (.base 5 (.d8 0xb8)) (by decide) (by decide) (by decide) 0x80)
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (memLoad s.external (gpr s 5 + (-72#64)) 32) ((0x80 : BitVec 32)) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF]

theorem x39ad [DataModel σ] (h : CertCursor itemCode origin s 0x39ad) :
    ∃ t, CertCursor itemCode origin t (if cond s 4 then 0x3fa9 else 0x39b3) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 4 then 0x3fa9 else 0x39b3)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000039ad)
      (jcc_rel32_effect_step 0x1000039ad 4 0x5f6) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000039ad)
      (jcc_rel32_effect_exact 0x1000039ad 4 0x5f6) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x3fa9 else pcAt 0x39b3) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x3e3e [DataModel σ] (h : CertCursor moreCode origin s 0x3e3e) (rd : DataReadable s (gpr s 5 + (-72#64)) 8) :
    ∃ t, CertCursor moreCode origin t 0x3e42 ∧
      gpr t = setReg (gpr s) 0 (memLoad s.external (gpr s 5 + (-72#64)) 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3e42
    (mov_r64_m64_effect_step_data 0x100003e3e 0x48 (by decide) 0 (.base 5 (.d8 0xb8)) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x100003e3e 0x48 (by decide) 0 (.base 5 (.d8 0xb8)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem x3e42 (h : CertCursor moreCode origin s 0x3e42) :
    ∃ t, CertCursor moreCode origin t 0x3e45 ∧
      gpr t = gpr s ∧
      cond t 2 = decide ((dword s 0).toNat < ((0x1 : BitVec 32)).toNat) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3e45
    (cmp_r32_imm8_effect_step 0x100003e42 0xf8 0x1 (by decide) (by decide))
    (cmp_r32_imm8_effect_exact 0x100003e42 0xf8 0x1 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 0) ((0x1 : BitVec 32)) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_2,f,Refine.cmpSpec_CF]

theorem x3e45 (h : CertCursor moreCode origin s 0x3e45) :
    ∃ t, CertCursor moreCode origin t 0x3e48 ∧
      gpr t = setReg (gpr s) 0 (((gpr s 0 + 0x1).setWidth 32).setWidth 64) ∧
      cond t 2 = cond s 2 := by
  obtain ⟨t,go,e⟩ := certExec h 0x3e48
    (lea_r32_effect_step 0x100003e45 0 (.base 0 (.d8 0x1)) (by decide) (by decide) (by decide))
    (lea_r32_effect_exact 0x100003e45 0 (.base 0 (.d8 0x1)) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · refine written (t := t) (s := s) (d := 0) e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl
  · have f : CoreTransfer.status t = CoreTransfer.status s :=
      e.agrees.agree .flags (by change _ ∉ [Component.reg 0,.rip]; decide) rfl
    rw [CoreTransfer.cond,CoreTransfer.cond,f]

theorem x3e48 [DataModel σ] (h : CertCursor moreCode origin s 0x3e48) (rd : DataReadable s (gpr s 5 + (-48#64)) 4) :
    ∃ t, CertCursor moreCode origin t 0x3e4b ∧
      gpr t = setReg (gpr s) 1 ((memLoad s.external (gpr s 5 + (-48#64)) 32).setWidth 64) ∧
      cond t 2 = cond s 2 := by
  obtain ⟨t,go,e⟩ := certExec h 0x3e4b
    (mov_r32_m32_low_effect_step_data 0x100003e48 1 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))
    (mov_r32_m32_low_effect_exact_data 0x100003e48 1 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · refine written (t := t) (s := s) (d := 1) e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl
  · have f : CoreTransfer.status t = CoreTransfer.status s :=
      e.agrees.agree .flags (by change _ ∉ [Component.reg 1,.rip]; decide) rfl
    rw [CoreTransfer.cond,CoreTransfer.cond,f]

theorem x3e4b (h : CertCursor moreCode origin s 0x3e4b) :
    ∃ t, CertCursor moreCode origin t 0x3e4f ∧
      gpr t = setReg (gpr s) 1 ((gpr s 1 + (gpr s 1 <<< (2 : Nat)) + 0)) ∧
      cond t 2 = cond s 2 := by
  obtain ⟨t,go,e⟩ := certExec h 0x3e4f
    (lea_r64_effect_step 0x100003e4b 0x48 (by decide) 1 (.sib 1 (some 1) 2 .none) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100003e4b 0x48 (by decide) 1 (.sib 1 (some 1) 2 .none) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · refine written (t := t) (s := s) (d := 1) e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl
  · have f : CoreTransfer.status t = CoreTransfer.status s :=
      e.agrees.agree .flags (by change _ ∉ [Component.reg 1,.rip]; decide) rfl
    rw [CoreTransfer.cond,CoreTransfer.cond,f]

theorem x3e4f [DataModel σ] (h : CertCursor moreCode origin s 0x3e4f) (rd : DataReadable s (gpr s 5 + (-56#64)) 4) :
    ∃ t, CertCursor moreCode origin t 0x3e52 ∧
      gpr t = setReg (gpr s) 6 ((memLoad s.external (gpr s 5 + (-56#64)) 32).setWidth 64) ∧
      cond t 2 = cond s 2 := by
  obtain ⟨t,go,e⟩ := certExec h 0x3e52
    (mov_r32_m32_low_effect_step_data 0x100003e4f 6 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))
    (mov_r32_m32_low_effect_exact_data 0x100003e4f 6 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · refine written (t := t) (s := s) (d := 6) e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl
  · have f : CoreTransfer.status t = CoreTransfer.status s :=
      e.agrees.agree .flags (by change _ ∉ [Component.reg 6,.rip]; decide) rfl
    rw [CoreTransfer.cond,CoreTransfer.cond,f]

theorem x3e52 (h : CertCursor moreCode origin s 0x3e52) :
    ∃ t, CertCursor moreCode origin t 0x3e55 ∧
      gpr t = setReg (gpr s) 6 ((dword s 6 - (0xffffffff + BitVec.ofNat 32 (CoreTransfer.status s).CF.toNat)).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3e55
    (X86Proofs.Lift.StepEffect.atFlags fun c => (sbb_r32_imm8_effect_step 0x100003e52 0xde 0xff c (by decide) (by decide)))
    (X86Proofs.Lift.StepExact.atFlags fun c => (sbb_r32_imm8_effect_exact 0x100003e52 0xde 0xff c (by decide) (by decide)))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.flags,.rip]; simp; exact ne) rfl

theorem x3e55 (h : CertCursor moreCode origin s 0x3e55) :
    ∃ t, CertCursor moreCode origin t 0x3e58 ∧
      gpr t = setReg (gpr s) 2 (gpr s 12) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3e58
    (mov_r64_r64_effect_step 0x100003e55 0x4c 0xe2 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100003e55 0x4c 0xe2 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem x3e58 [DataModel σ] (h : CertCursor moreCode origin s 0x3e58) (rd : DataReadable s (gpr s 12 + (gpr s 1 <<< (2 : Nat)) + 0x10) 4) :
    ∃ t, CertCursor moreCode origin t 0x3e5d ∧
      gpr t = setReg (gpr s) 6 ((dword s 6 + memLoad s.external (gpr s 12 + (gpr s 1 <<< (2 : Nat)) + 0x10) 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3e5d
    (add_r32_m32_rex_effect_step_data 0x100003e58 0x41 (by decide) 6 (.sib 12 (some 1) 2 (.d8 0x10)) (by decide) (by decide) (by decide))
    (add_r32_m32_rex_effect_exact_data 0x100003e58 0x41 (by decide) 6 (.sib 12 (some 1) 2 (.d8 0x10)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.flags,.rip]; simp; exact ne) rfl

theorem x3e5d [DataModel σ] (h : CertCursor moreCode origin s 0x3e5d) (rd : DataReadable s (gpr s 12 + (gpr s 1 <<< (2 : Nat)) + 0xc) 4) :
    ∃ t, CertCursor moreCode origin t 0x3e62 ∧
      gpr t = setReg (gpr s) 6 ((dword s 6 - memLoad s.external (gpr s 12 + (gpr s 1 <<< (2 : Nat)) + 0xc) 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3e62
    (sub_r32_m32_rex_effect_step_data 0x100003e5d 0x41 (by decide) 6 (.sib 12 (some 1) 2 (.d8 0xc)) (by decide) (by decide) (by decide))
    (sub_r32_m32_rex_effect_exact_data 0x100003e5d 0x41 (by decide) 6 (.sib 12 (some 1) 2 (.d8 0xc)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.flags,.rip]; simp; exact ne) rfl

theorem x3e62 [DataModel σ] (h : Binary.Site moreCode s 0x3e62)
    (w : DataWritable s (gpr s 5 + (-56#64)) 4) :
    ∃ t, Checked.PutBlock s t 0x3e65 (gpr s 5 + (-56#64)) (dword s 6) := by
  refine Checked.putBlock (n := 32) h 0x3e65 w (dword s 6)
    (mov_m32_r32_low_effect_step_data 0x100003e62 6 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))
    (mov_m32_r32_low_effect_exact_data 0x100003e62 6 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM32R32LowEffect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM32R32LowEffect]) rfl)

theorem x3e65 [DataModel σ] (h : CertCursor moreCode origin s 0x3e65) (rd : DataReadable s (gpr s 12 + (gpr s 1 <<< (2 : Nat)) + 0x4) 4) :
    ∃ t, CertCursor moreCode origin t 0x3e6a ∧
      gpr t = setReg (gpr s) 1 ((memLoad s.external (gpr s 12 + (gpr s 1 <<< (2 : Nat)) + 0x4) 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3e6a
    (mov_r32_m32_effect_step_data 0x100003e65 0x41 (by decide) 1 (.sib 12 (some 1) 2 (.d8 0x4)) (by decide) (by decide) (by decide))
    (mov_r32_m32_effect_exact_data 0x100003e65 0x41 (by decide) 1 (.sib 12 (some 1) 2 (.d8 0x4)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem x3e6a [DataModel σ] (h : Binary.Site moreCode s 0x3e6a)
    (w : DataWritable s (gpr s 5 + (-72#64)) 8) :
    ∃ t, Checked.PutBlock s t 0x3e6e (gpr s 5 + (-72#64)) (gpr s 0) := by
  refine Checked.putBlock (n := 64) h 0x3e6e w (gpr s 0)
    (mov_m64_r64_effect_step_data 0x100003e6a 0x48 (by decide) 0 (.base 5 (.d8 0xb8)) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x100003e6a 0x48 (by decide) 0 (.base 5 (.d8 0xb8)) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM64R64Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM64R64Effect]) rfl)

theorem x3e6e [DataModel σ] (h : CertCursor moreCode origin s 0x3e6e) (rd : DataReadable s (gpr s 5 + (-144#64)) 8) :
    ∃ t, CertCursor moreCode origin t 0x3e75 ∧
      gpr t = setReg (gpr s) 0 (memLoad s.external (gpr s 5 + (-144#64)) 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3e75
    (mov_r64_m64_effect_step_data 0x100003e6e 0x48 (by decide) 0 (.base 5 (.d32 0xffffff70)) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x100003e6e 0x48 (by decide) 0 (.base 5 (.d32 0xffffff70)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem x3e75 [DataModel σ] (h : Binary.Site moreCode s 0x3e75)
    (w : DataWritable s (gpr s 5 + (-48#64)) 4) :
    ∃ t, Checked.PutBlock s t 0x3e78 (gpr s 5 + (-48#64)) (dword s 1) := by
  refine Checked.putBlock (n := 32) h 0x3e78 w (dword s 1)
    (mov_m32_r32_low_effect_step_data 0x100003e75 1 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))
    (mov_m32_r32_low_effect_exact_data 0x100003e75 1 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM32R32LowEffect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM32R32LowEffect]) rfl)

theorem x3e78 [DataModel σ] (h : CertCursor moreCode origin s 0x3e78) (rd : DataReadable s (gpr s 0 + 0) 4) :
    ∃ t, CertCursor moreCode origin t 0x3e7a ∧
      gpr t = gpr s ∧
      cond t 2 = decide ((dword s 1).toNat < (memLoad s.external (gpr s 0 + 0) 32).toNat) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3e7a
    (cmp_r32_m32_effect_step_data 0x100003e78 1 (.base 0 .none) (by decide) (by decide) (by decide))
    (cmp_r32_m32_effect_exact_data 0x100003e78 1 (.base 0 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 1) (memLoad s.external (gpr s 0 + 0) 32) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_2,f,Refine.cmpSpec_CF]

theorem x3e7a [DataModel σ] (h : CertCursor moreCode origin s 0x3e7a) :
    ∃ t, CertCursor moreCode origin t (if cond s 2 then 0x39a6 else 0x3e80) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 2 then 0x39a6 else 0x3e80)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100003e7a)
      (jcc_rel32_effect_step 0x100003e7a 2 0xfffffb26) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100003e7a)
      (jcc_rel32_effect_exact 0x100003e7a 2 0xfffffb26) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 2 then pcAt 0x39a6 else pcAt 0x3e80) = _; cases cond s 2 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked.Project
