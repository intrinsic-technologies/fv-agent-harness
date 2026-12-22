import Harness.Proofs.ProcessService.HighHistoryFrame
import Harness.Proofs.HighResponseFrame
import Harness.Proofs.ServiceDecodeQuoteOps

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

namespace JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked.Quote
open Transport
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open _root_.JobChannel.Harness

variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u origin : X86.State σ}

theorem x4289 (h : CertCursor quotedCode origin s 0x4289) :
    ∃ t, CertCursor quotedCode origin t 0x428b ∧
      gpr t = gpr s ∧
      cond t 4 = (dword s 0 == 0) := by
  obtain ⟨t,go,e⟩ := certExec h 0x428b
    (test_r32_r32_effect_step 0x100004289 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x100004289 0xc0 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((dword s 0 &&& dword s 0) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,f,BitVec.and_self]

theorem x428b [DataModel σ] (h : CertCursor quotedCode origin s 0x428b) :
    ∃ t, CertCursor quotedCode origin t (if cond s 4 then 0x4374 else 0x4291) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 4 then 0x4374 else 0x4291)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000428b)
      (jcc_rel32_effect_step 0x10000428b 4 0xe3) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000428b)
      (jcc_rel32_effect_exact 0x10000428b 4 0xe3) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x4374 else pcAt 0x4291) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x4291 [DataModel σ] (h : CertCursor quotedCode origin s 0x4291) (rd : DataReadable s (gpr s 5 + (-48#64)) 4) :
    ∃ t, CertCursor quotedCode origin t 0x4294 ∧
      gpr t = setReg (gpr s) 0 ((memLoad s.external (gpr s 5 + (-48#64)) 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x4294
    (mov_r32_m32_low_effect_step_data 0x100004291 0 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))
    (mov_r32_m32_low_effect_exact_data 0x100004291 0 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem x4294 (h : CertCursor quotedCode origin s 0x4294) :
    ∃ t, CertCursor quotedCode origin t 0x4299 ∧
      gpr t = gpr s ∧
      cond t 2 = decide ((dword s 0).toNat < ((0xdc00 : BitVec 32)).toNat) := by
  obtain ⟨t,go,e⟩ := certExec h 0x4299
    (cmp_eax_imm32_effect_step 0x100004294 0xdc00)
    (cmp_eax_imm32_effect_exact 0x100004294 0xdc00)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 0) ((0xdc00 : BitVec 32)) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_2,f,Refine.cmpSpec_CF]

theorem x4299 [DataModel σ] (h : CertCursor quotedCode origin s 0x4299) :
    ∃ t, CertCursor quotedCode origin t (if cond s 2 then 0x4374 else 0x429f) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 2 then 0x4374 else 0x429f)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100004299)
      (jcc_rel32_effect_step 0x100004299 2 0xd5) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100004299)
      (jcc_rel32_effect_exact 0x100004299 2 0xd5) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 2 then pcAt 0x4374 else pcAt 0x429f) = _; cases cond s 2 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x429f (h : CertCursor quotedCode origin s 0x429f) :
    ∃ t, CertCursor quotedCode origin t 0x42a4 ∧
      gpr t = gpr s ∧
      cond t 3 = !decide ((dword s 0).toNat < ((0xe000 : BitVec 32)).toNat) := by
  obtain ⟨t,go,e⟩ := certExec h 0x42a4
    (cmp_eax_imm32_effect_step 0x10000429f 0xe000)
    (cmp_eax_imm32_effect_exact 0x10000429f 0xe000)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 0) ((0xe000 : BitVec 32)) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_3,f,Refine.cmpSpec_CF]

theorem x42a4 [DataModel σ] (h : CertCursor quotedCode origin s 0x42a4) :
    ∃ t, CertCursor quotedCode origin t (if cond s 3 then 0x4374 else 0x42aa) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 3 then 0x4374 else 0x42aa)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000042a4)
      (jcc_rel32_effect_step 0x1000042a4 3 0xca) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000042a4)
      (jcc_rel32_effect_exact 0x1000042a4 3 0xca) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 3 then pcAt 0x4374 else pcAt 0x42aa) = _; cases cond s 3 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x42aa (h : CertCursor quotedCode origin s 0x42aa) :
    ∃ t, CertCursor quotedCode origin t 0x42ae ∧
      gpr t = setReg (gpr s) 14 ((dword s 14 <<< (0xa : Nat)).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x42ae
    (shl_r32_imm8_rex_effect_step 0x1000042aa 0x41 0xe6 0xa (by decide) (by decide) (by decide))
    (shl_r32_imm8_rex_effect_exact 0x1000042aa 0x41 0xe6 0xa (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 14) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 14,.flags,.rip]; simp; exact ne) rfl

theorem x42ae (h : CertCursor quotedCode origin s 0x42ae) :
    ∃ t, CertCursor quotedCode origin t 0x42b1 ∧
      gpr t = setReg (gpr s) 14 ((dword s 14 + dword s 0).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x42b1
    (add_r32_r32_rex_effect_step 0x1000042ae 0x41 0xc6 (by decide) (by decide))
    (add_r32_r32_rex_effect_exact 0x1000042ae 0x41 0xc6 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 14) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 14,.flags,.rip]; simp; exact ne) rfl

theorem x42b1 (h : CertCursor quotedCode origin s 0x42b1) :
    ∃ t, CertCursor quotedCode origin t 0x42b8 ∧
      gpr t = setReg (gpr s) 14 ((dword s 14 + 0xfca02400).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x42b8
    (add_r32_imm32_rex_effect_step 0x1000042b1 0x41 0xc6 0xfca02400 (by decide) (by decide) (by decide))
    (add_r32_imm32_rex_effect_exact 0x1000042b1 0x41 0xc6 0xfca02400 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 14) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 14,.flags,.rip]; simp; exact ne) rfl

theorem x42b8 [DataModel σ] (h : Binary.Site quotedCode s 0x42b8)
    (w : DataWritable s (gpr s 5 + (-44#64)) 4) :
    ∃ t, Checked.PutBlock s t 0x42bc (gpr s 5 + (-44#64)) (dword s 14) := by
  refine Checked.putBlock (n := 32) h 0x42bc w (dword s 14)
    (mov_m32_r32_effect_step_data 0x1000042b8 0x44 (by decide) 6 (.base 5 (.d8 0xd4)) (by decide) (by decide) (by decide))
    (mov_m32_r32_effect_exact_data 0x1000042b8 0x44 (by decide) 6 (.base 5 (.d8 0xd4)) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM32R32Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM32R32Effect]) rfl)

theorem x42bc (h : CertCursor quotedCode origin s 0x42bc) :
    ∃ t, CertCursor quotedCode origin t 0x42bf ∧
      gpr t = setReg (gpr s) 6 (gpr s 15) := by
  obtain ⟨t,go,e⟩ := certExec h 0x42bf
    (mov_r64_r64_effect_step 0x1000042bc 0x4c 0xfe (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x1000042bc 0x4c 0xfe (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem x42bf (h : CertCursor quotedCode origin s 0x42bf) :
    ∃ t, CertCursor quotedCode origin t 0x42c9 ∧
      gpr t = setReg (gpr s) 7 (0x400000000002001) := by
  obtain ⟨t,go,e⟩ := certExec h 0x42c9
    (mov_r64_imm64_effect_step 0x1000042bf 0x48 0xbf (by decide) (by decide) 0x400000000002001)
    (mov_r64_imm64_effect_exact 0x1000042bf 0x48 0xbf (by decide) (by decide) 0x400000000002001)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem x42c9 (h : CertCursor quotedCode origin s 0x42c9) :
    ∃ t, CertCursor quotedCode origin t 0x42ce ∧
      gpr t = setReg (gpr s) 1 (((0xe0 : BitVec 32)).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x42ce
    (mov_r32_imm32_effect_step 0x1000042c9 0xb9 (by decide) 0xe0)
    (mov_r32_imm32_effect_exact 0x1000042c9 0xb9 (by decide) 0xe0)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem x42ce (h : CertCursor quotedCode origin s 0x42ce) :
    ∃ t, CertCursor quotedCode origin t 0x42d2 ∧
      gpr t = setReg (gpr s) 14 ((dword s 14 >>> (0x12 : Nat)).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x42d2
    (shr_r32_imm8_rex_effect_step 0x1000042ce 0x41 0xee 0x12 (by decide) (by decide) (by decide))
    (shr_r32_imm8_rex_effect_exact 0x1000042ce 0x41 0xee 0x12 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 14) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 14,.flags,.rip]; simp; exact ne) rfl

theorem x42d2 (h : CertCursor quotedCode origin s 0x42d2) :
    ∃ t, CertCursor quotedCode origin t 0x42d6 ∧
      gpr t = setReg (gpr s) 14 (mergeGPR 8 (octet s 14 ||| 0xf0) (gpr s 14)) := by
  obtain ⟨t,go,e⟩ := certExec h 0x42d6
    (or_r8_imm8_rex_effect_step 0x1000042d2 0x41 0xce 0xf0 (by decide) (by decide) (by decide))
    (or_r8_imm8_rex_effect_exact 0x1000042d2 0x41 0xce 0xf0 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 14) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 14,.flags,.rip]; simp; exact ne) rfl

theorem x42d6 [DataModel σ] (h : Binary.Site quotedCode s 0x42d6)
    (w : DataWritable s (gpr s 13 + 0x0) 1) :
    ∃ t, Checked.PutBlock s t 0x42da (gpr s 13 + 0x0) (octet s 14) := by
  refine Checked.putBlock (n := 8) h 0x42da w (octet s 14)
    (mov_m8_r8_rex_effect_step_data 0x1000042d6 0x45 (by decide) 6 (.base 13 (.d8 0x0)) (by decide) (by decide) (by decide))
    (mov_m8_r8_rex_effect_exact_data 0x1000042d6 0x45 (by decide) 6 (.base 13 (.d8 0x0)) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM8R8Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM8R8Effect]) rfl)

theorem x42da (h : CertCursor quotedCode origin s 0x42da) :
    ∃ t, CertCursor quotedCode origin t 0x42dd ∧
      gpr t = setReg (gpr s) 13 (gpr s 13 + 1) := by
  obtain ⟨t,go,e⟩ := certExec h 0x42dd
    (inc_r64_effect_step 0x1000042da 0x49 0xc5 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x1000042da 0x49 0xc5 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 13) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 13,.flags,.rip]; simp; exact ne) rfl

theorem x42dd [DataModel σ] (h : CertCursor quotedCode origin s 0x42dd) (rd : DataReadable s (gpr s 5 + (-44#64)) 4) :
    ∃ t, CertCursor quotedCode origin t 0x42e1 ∧
      gpr t = setReg (gpr s) 14 ((memLoad s.external (gpr s 5 + (-44#64)) 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x42e1
    (mov_r32_m32_effect_step_data 0x1000042dd 0x44 (by decide) 6 (.base 5 (.d8 0xd4)) (by decide) (by decide) (by decide))
    (mov_r32_m32_effect_exact_data 0x1000042dd 0x44 (by decide) 6 (.base 5 (.d8 0xd4)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 14) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 14,.rip]; simp; exact ne) rfl

theorem x42e1 (h : CertCursor quotedCode origin s 0x42e1) :
    ∃ t, CertCursor quotedCode origin t 0x42e8 ∧
      gpr t = gpr s ∧
      cond t 2 = decide ((dword s 14).toNat < ((0x800 : BitVec 32)).toNat) := by
  obtain ⟨t,go,e⟩ := certExec h 0x42e8
    (cmp_r32_imm32_rex_effect_step 0x1000042e1 0x41 0xfe 0x800 (by decide) (by decide) (by decide))
    (cmp_r32_imm32_rex_effect_exact 0x1000042e1 0x41 0xfe 0x800 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 14) ((0x800 : BitVec 32)) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_2,f,Refine.cmpSpec_CF]

theorem x42e8 [DataModel σ] (h : CertCursor quotedCode origin s 0x42e8) :
    ∃ t, CertCursor quotedCode origin t (if cond s 2 then 0x430f else 0x42ea) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 2 then 0x430f else 0x42ea)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000042e8)
      (jcc_rel8_effect_step 0x1000042e8 2 0x25) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000042e8)
      (jcc_rel8_effect_exact 0x1000042e8 2 0x25) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 2 then pcAt 0x430f else pcAt 0x42ea) = _; cases cond s 2 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x42ea (h : CertCursor quotedCode origin s 0x42ea) :
    ∃ t, CertCursor quotedCode origin t 0x42f1 ∧
      gpr t = gpr s ∧
      cond t 2 = decide ((dword s 14).toNat < ((0x10000 : BitVec 32)).toNat) := by
  obtain ⟨t,go,e⟩ := certExec h 0x42f1
    (cmp_r32_imm32_rex_effect_step 0x1000042ea 0x41 0xfe 0x10000 (by decide) (by decide) (by decide))
    (cmp_r32_imm32_rex_effect_exact 0x1000042ea 0x41 0xfe 0x10000 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 14) ((0x10000 : BitVec 32)) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_2,f,Refine.cmpSpec_CF]

theorem x42f1 (h : CertCursor quotedCode origin s 0x42f1) :
    ∃ t, CertCursor quotedCode origin t 0x42f6 ∧
      gpr t = setReg (gpr s) 0 (((0x80 : BitVec 32)).setWidth 64) ∧ cond t 2 = cond s 2 := by
  obtain ⟨t,go,e⟩ := certExec h 0x42f6
    (mov_r32_imm32_effect_step 0x1000042f1 0xb8 (by decide) 0x80)
    (mov_r32_imm32_effect_exact 0x1000042f1 0xb8 (by decide) 0x80)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · refine written (t := t) (s := s) (d := 0) e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl
  · have f : CoreTransfer.status t = CoreTransfer.status s :=
      e.agrees.agree .flags (by change _ ∉ [Component.reg 0,.rip]; decide) rfl
    rw [CoreTransfer.cond,CoreTransfer.cond,f]

theorem x42f6 (h : CertCursor quotedCode origin s 0x42f6) :
    ∃ t, CertCursor quotedCode origin t 0x42f9 ∧
      gpr t = setReg (gpr s) 0 ((if cond s 2 then dword s 1 else dword s 0).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x42f9
    (X86Proofs.Lift.StepEffect.atFlags fun c => (cmov_r32_r32_effect_step 0x1000042f6 2 0xc1 (by decide) c))
    (X86Proofs.Lift.StepExact.atFlags fun c => (cmov_r32_r32_effect_exact 0x1000042f6 2 0xc1 (by decide) c))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem x42f9 (h : CertCursor quotedCode origin s 0x42f9) :
    ∃ t, CertCursor quotedCode origin t 0x42fd ∧
      gpr t = setReg (gpr s) 14 ((dword s 14 >>> (0xc : Nat)).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x42fd
    (shr_r32_imm8_rex_effect_step 0x1000042f9 0x41 0xee 0xc (by decide) (by decide) (by decide))
    (shr_r32_imm8_rex_effect_exact 0x1000042f9 0x41 0xee 0xc (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 14) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 14,.flags,.rip]; simp; exact ne) rfl

theorem x42fd (h : CertCursor quotedCode origin s 0x42fd) :
    ∃ t, CertCursor quotedCode origin t 0x4301 ∧
      gpr t = setReg (gpr s) 14 ((dword s 14 &&& 0x3f).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x4301
    (and_r32_imm8_rex_effect_step 0x1000042fd 0x41 0xe6 0x3f (by decide) (by decide) (by decide))
    (and_r32_imm8_rex_effect_exact 0x1000042fd 0x41 0xe6 0x3f (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 14) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 14,.flags,.rip]; simp; exact ne) rfl

theorem x4301 (h : CertCursor quotedCode origin s 0x4301) :
    ∃ t, CertCursor quotedCode origin t 0x4304 ∧
      gpr t = setReg (gpr s) 14 ((dword s 14 ||| dword s 0).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x4304
    (or_r32_r32_rex_effect_step 0x100004301 0x41 0xc6 (by decide) (by decide))
    (or_r32_r32_rex_effect_exact 0x100004301 0x41 0xc6 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 14) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 14,.flags,.rip]; simp; exact ne) rfl

theorem x4304 [DataModel σ] (h : Binary.Site quotedCode s 0x4304)
    (w : DataWritable s (gpr s 13 + 0x0) 1) :
    ∃ t, Checked.PutBlock s t 0x4308 (gpr s 13 + 0x0) (octet s 14) := by
  refine Checked.putBlock (n := 8) h 0x4308 w (octet s 14)
    (mov_m8_r8_rex_effect_step_data 0x100004304 0x45 (by decide) 6 (.base 13 (.d8 0x0)) (by decide) (by decide) (by decide))
    (mov_m8_r8_rex_effect_exact_data 0x100004304 0x45 (by decide) 6 (.base 13 (.d8 0x0)) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM8R8Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM8R8Effect]) rfl)

theorem x4308 (h : CertCursor quotedCode origin s 0x4308) :
    ∃ t, CertCursor quotedCode origin t 0x430b ∧
      gpr t = setReg (gpr s) 13 (gpr s 13 + 1) := by
  obtain ⟨t,go,e⟩ := certExec h 0x430b
    (inc_r64_effect_step 0x100004308 0x49 0xc5 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x100004308 0x49 0xc5 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 13) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 13,.flags,.rip]; simp; exact ne) rfl

theorem x430b [DataModel σ] (h : CertCursor quotedCode origin s 0x430b) (rd : DataReadable s (gpr s 5 + (-44#64)) 4) :
    ∃ t, CertCursor quotedCode origin t 0x430f ∧
      gpr t = setReg (gpr s) 14 ((memLoad s.external (gpr s 5 + (-44#64)) 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x430f
    (mov_r32_m32_effect_step_data 0x10000430b 0x44 (by decide) 6 (.base 5 (.d8 0xd4)) (by decide) (by decide) (by decide))
    (mov_r32_m32_effect_exact_data 0x10000430b 0x44 (by decide) 6 (.base 5 (.d8 0xd4)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 14) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 14,.rip]; simp; exact ne) rfl

theorem x430f (h : CertCursor quotedCode origin s 0x430f) :
    ∃ t, CertCursor quotedCode origin t 0x4316 ∧
      gpr t = gpr s ∧
      cond t 2 = decide ((dword s 14).toNat < ((0x80 : BitVec 32)).toNat) := by
  obtain ⟨t,go,e⟩ := certExec h 0x4316
    (cmp_r32_imm32_rex_effect_step 0x10000430f 0x41 0xfe 0x80 (by decide) (by decide) (by decide))
    (cmp_r32_imm32_rex_effect_exact 0x10000430f 0x41 0xfe 0x80 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 14) ((0x80 : BitVec 32)) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_2,f,Refine.cmpSpec_CF]

theorem x4316 [DataModel σ] (h : CertCursor quotedCode origin s 0x4316) :
    ∃ t, CertCursor quotedCode origin t (if cond s 2 then 0x434c else 0x4318) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 2 then 0x434c else 0x4318)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100004316)
      (jcc_rel8_effect_step 0x100004316 2 0x34) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100004316)
      (jcc_rel8_effect_exact 0x100004316 2 0x34) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 2 then pcAt 0x434c else pcAt 0x4318) = _; cases cond s 2 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x4318 (h : CertCursor quotedCode origin s 0x4318) :
    ∃ t, CertCursor quotedCode origin t 0x431a ∧
      gpr t = setReg (gpr s) 0 ((dword s 0 ^^^ dword s 0).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x431a
    (xor_r32_r32_effect_step 0x100004318 0xc0 (by decide))
    (xor_r32_r32_effect_exact 0x100004318 0xc0 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem x431a (h : CertCursor quotedCode origin s 0x431a) :
    ∃ t, CertCursor quotedCode origin t 0x4321 ∧
      gpr t = gpr s ∧
      cond t 2 = decide ((dword s 14).toNat < ((0x800 : BitVec 32)).toNat) := by
  obtain ⟨t,go,e⟩ := certExec h 0x4321
    (cmp_r32_imm32_rex_effect_step 0x10000431a 0x41 0xfe 0x800 (by decide) (by decide) (by decide))
    (cmp_r32_imm32_rex_effect_exact 0x10000431a 0x41 0xfe 0x800 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 14) ((0x800 : BitVec 32)) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_2,f,Refine.cmpSpec_CF]

theorem x4321 (h : CertCursor quotedCode origin s 0x4321) :
    ∃ t, CertCursor quotedCode origin t 0x4324 ∧
      gpr t = setReg (gpr s) 0 (mergeGPR 8 (if cond s 2 then 1 else 0) (gpr s 0)) := by
  obtain ⟨t,go,e⟩ := certExec h 0x4324
    (X86Proofs.Lift.StepEffect.atFlags fun c => (setcc_r8_effect_step 0x100004321 2 0xc0 (by decide) (by decide) c))
    (X86Proofs.Lift.StepExact.atFlags fun c => (setcc_r8_effect_exact 0x100004321 2 0xc0 (by decide) (by decide) c))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem x4324 (h : CertCursor quotedCode origin s 0x4324) :
    ∃ t, CertCursor quotedCode origin t 0x4327 ∧
      gpr t = setReg (gpr s) 0 ((dword s 0 <<< (0x6 : Nat)).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x4327
    (shl_r32_imm8_effect_step 0x100004324 0xe0 0x6 (by decide) (by decide))
    (shl_r32_imm8_effect_exact 0x100004324 0xe0 0x6 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem x4327 (h : CertCursor quotedCode origin s 0x4327) :
    ∃ t, CertCursor quotedCode origin t 0x432b ∧
      gpr t = setReg (gpr s) 14 ((dword s 14 >>> (0x6 : Nat)).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x432b
    (shr_r32_imm8_rex_effect_step 0x100004327 0x41 0xee 0x6 (by decide) (by decide) (by decide))
    (shr_r32_imm8_rex_effect_exact 0x100004327 0x41 0xee 0x6 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 14) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 14,.flags,.rip]; simp; exact ne) rfl

theorem x432b (h : CertCursor quotedCode origin s 0x432b) :
    ∃ t, CertCursor quotedCode origin t 0x432f ∧
      gpr t = setReg (gpr s) 14 ((dword s 14 &&& 0x3f).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x432f
    (and_r32_imm8_rex_effect_step 0x10000432b 0x41 0xe6 0x3f (by decide) (by decide) (by decide))
    (and_r32_imm8_rex_effect_exact 0x10000432b 0x41 0xe6 0x3f (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 14) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 14,.flags,.rip]; simp; exact ne) rfl

theorem x432f (h : CertCursor quotedCode origin s 0x432f) :
    ∃ t, CertCursor quotedCode origin t 0x4332 ∧
      gpr t = setReg (gpr s) 14 ((dword s 14 ||| dword s 0).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x4332
    (or_r32_r32_rex_effect_step 0x10000432f 0x41 0xc6 (by decide) (by decide))
    (or_r32_r32_rex_effect_exact 0x10000432f 0x41 0xc6 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 14) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 14,.flags,.rip]; simp; exact ne) rfl

theorem x4332 (h : CertCursor quotedCode origin s 0x4332) :
    ∃ t, CertCursor quotedCode origin t 0x4336 ∧
      gpr t = setReg (gpr s) 14 (mergeGPR 8 (octet s 14 ||| 0x80) (gpr s 14)) := by
  obtain ⟨t,go,e⟩ := certExec h 0x4336
    (or_r8_imm8_rex_effect_step 0x100004332 0x41 0xce 0x80 (by decide) (by decide) (by decide))
    (or_r8_imm8_rex_effect_exact 0x100004332 0x41 0xce 0x80 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 14) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 14,.flags,.rip]; simp; exact ne) rfl

theorem x4336 [DataModel σ] (h : Binary.Site quotedCode s 0x4336)
    (w : DataWritable s (gpr s 13 + 0x0) 1) :
    ∃ t, Checked.PutBlock s t 0x433a (gpr s 13 + 0x0) (octet s 14) := by
  refine Checked.putBlock (n := 8) h 0x433a w (octet s 14)
    (mov_m8_r8_rex_effect_step_data 0x100004336 0x45 (by decide) 6 (.base 13 (.d8 0x0)) (by decide) (by decide) (by decide))
    (mov_m8_r8_rex_effect_exact_data 0x100004336 0x45 (by decide) 6 (.base 13 (.d8 0x0)) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM8R8Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM8R8Effect]) rfl)

theorem x433a (h : CertCursor quotedCode origin s 0x433a) :
    ∃ t, CertCursor quotedCode origin t 0x433d ∧
      gpr t = setReg (gpr s) 13 (gpr s 13 + 1) := by
  obtain ⟨t,go,e⟩ := certExec h 0x433d
    (inc_r64_effect_step 0x10000433a 0x49 0xc5 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x10000433a 0x49 0xc5 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 13) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 13,.flags,.rip]; simp; exact ne) rfl

theorem x433d [DataModel σ] (h : CertCursor quotedCode origin s 0x433d) (rd : DataReadable s (gpr s 5 + (-44#64)) 4) :
    ∃ t, CertCursor quotedCode origin t 0x4341 ∧
      gpr t = setReg (gpr s) 14 ((memLoad s.external (gpr s 5 + (-44#64)) 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x4341
    (mov_r32_m32_effect_step_data 0x10000433d 0x44 (by decide) 6 (.base 5 (.d8 0xd4)) (by decide) (by decide) (by decide))
    (mov_r32_m32_effect_exact_data 0x10000433d 0x44 (by decide) 6 (.base 5 (.d8 0xd4)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 14) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 14,.rip]; simp; exact ne) rfl

theorem x4341 (h : CertCursor quotedCode origin s 0x4341) :
    ∃ t, CertCursor quotedCode origin t 0x4345 ∧
      gpr t = setReg (gpr s) 14 ((dword s 14 &&& 0x3f).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x4345
    (and_r32_imm8_rex_effect_step 0x100004341 0x41 0xe6 0x3f (by decide) (by decide) (by decide))
    (and_r32_imm8_rex_effect_exact 0x100004341 0x41 0xe6 0x3f (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 14) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 14,.flags,.rip]; simp; exact ne) rfl

theorem x4345 (h : CertCursor quotedCode origin s 0x4345) :
    ∃ t, CertCursor quotedCode origin t 0x434c ∧
      gpr t = setReg (gpr s) 14 ((dword s 14 ||| 0x80).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x434c
    (or_r32_imm32_rex_effect_step 0x100004345 0x41 0xce 0x80 (by decide) (by decide) (by decide))
    (or_r32_imm32_rex_effect_exact 0x100004345 0x41 0xce 0x80 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 14) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 14,.flags,.rip]; simp; exact ne) rfl

theorem x434c [DataModel σ] (h : Binary.Site quotedCode s 0x434c)
    (w : DataWritable s (gpr s 13 + 0x0) 1) :
    ∃ t, Checked.PutBlock s t 0x4350 (gpr s 13 + 0x0) (octet s 14) := by
  refine Checked.putBlock (n := 8) h 0x4350 w (octet s 14)
    (mov_m8_r8_rex_effect_step_data 0x10000434c 0x45 (by decide) 6 (.base 13 (.d8 0x0)) (by decide) (by decide) (by decide))
    (mov_m8_r8_rex_effect_exact_data 0x10000434c 0x45 (by decide) 6 (.base 13 (.d8 0x0)) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM8R8Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM8R8Effect]) rfl)

theorem x4350 (h : CertCursor quotedCode origin s 0x4350) :
    ∃ t, CertCursor quotedCode origin t 0x4353 ∧
      gpr t = setReg (gpr s) 13 (gpr s 13 + 1) := by
  obtain ⟨t,go,e⟩ := certExec h 0x4353
    (inc_r64_effect_step 0x100004350 0x49 0xc5 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x100004350 0x49 0xc5 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 13) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 13,.flags,.rip]; simp; exact ne) rfl

theorem x4353 [DataModel σ] (h : CertCursor quotedCode origin s 0x4353) (rd : DataReadable s (gpr s 3 + 0x8) 8) :
    ∃ t, CertCursor quotedCode origin t 0x4357 ∧
      gpr t = setReg (gpr s) 0 (memLoad s.external (gpr s 3 + 0x8) 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x4357
    (mov_r64_m64_effect_step_data 0x100004353 0x48 (by decide) 0 (.base 3 (.d8 0x8)) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x100004353 0x48 (by decide) 0 (.base 3 (.d8 0x8)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem x4357 [DataModel σ] (h : CertCursor quotedCode origin s 0x4357) (rd : DataReadable s (gpr s 3 + 0x10) 8) :
    ∃ t, CertCursor quotedCode origin t 0x435b ∧
      gpr t = setReg (gpr s) 1 (memLoad s.external (gpr s 3 + 0x10) 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x435b
    (mov_r64_m64_effect_step_data 0x100004357 0x48 (by decide) 1 (.base 3 (.d8 0x10)) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x100004357 0x48 (by decide) 1 (.base 3 (.d8 0x10)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem x435b (h : CertCursor quotedCode origin s 0x435b) :
    ∃ t, CertCursor quotedCode origin t 0x435e ∧
      gpr t = gpr s ∧
      cond t 2 = decide ((gpr s 0).toNat < (gpr s 1).toNat) := by
  obtain ⟨t,go,e⟩ := certExec h 0x435e
    (cmp_r64_r64_effect_step 0x10000435b 0x48 0xc8 (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x10000435b 0x48 0xc8 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (gpr s 0) (gpr s 1) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_2,f,Refine.cmpSpec_CF]

theorem x435e [DataModel σ] (h : CertCursor quotedCode origin s 0x435e) :
    ∃ t, CertCursor quotedCode origin t (if cond s 2 then 0x4105 else 0x4364) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 2 then 0x4105 else 0x4364)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000435e)
      (jcc_rel32_effect_step 0x10000435e 2 0xfffffda1) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000435e)
      (jcc_rel32_effect_exact 0x10000435e 2 0xfffffda1) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 2 then pcAt 0x4105 else pcAt 0x4364) = _; cases cond s 2 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x4364 (h : CertCursor quotedCode origin s 0x4364) :
    ∃ t, CertCursor quotedCode origin t 0x4367 ∧
      gpr t = setReg (gpr s) 12 ((dword s 12 ^^^ dword s 12).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x4367
    (xor_r32_r32_rex_effect_step 0x100004364 0x45 0xe4 (by decide) (by decide))
    (xor_r32_r32_rex_effect_exact 0x100004364 0x45 0xe4 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 12) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 12,.flags,.rip]; simp; exact ne) rfl

theorem x4367 [DataModel σ] [StackModel σ] (h : CertCursor quotedCode origin s 0x4367) :
    ∃ t, CertCursor quotedCode origin t 0x4374 ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h 0x4374
    (jmp_rel8_effect_step_data 0x100004367 0xb (Nat.lt_of_lt_of_le (by decide) h.wide))
    (jmp_rel8_effect_exact_data 0x100004367 0xb (Nat.lt_of_lt_of_le (by decide) h.wide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x4369 [DataModel σ] (h : Binary.Site quotedCode s 0x4369)
    (w : DataWritable s (gpr s 13 + 0x0) 1) :
    ∃ t, Checked.PutBlock s t 0x436e (gpr s 13 + 0x0) (0#8) := by
  refine Checked.putBlock (n := 8) h 0x436e w (0#8)
    (mov_m8_imm8_rex_effect_step_data 0x100004369 0x41 (by decide) (.base 13 (.d8 0x0)) (by decide) (by decide) (by decide) 0x0)
    (mov_m8_imm8_rex_effect_exact_data 0x100004369 0x41 (by decide) (.base 13 (.d8 0x0)) (by decide) (by decide) (by decide) 0x0)
    ⟨h.rip,w⟩ rfl rfl (by rw [movM8Imm8RexEffect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM8Imm8RexEffect]) rfl)

theorem x436e (h : CertCursor quotedCode origin s 0x436e) :
    ∃ t, CertCursor quotedCode origin t 0x4374 ∧
      gpr t = setReg (gpr s) 12 (((0x1 : BitVec 32)).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x4374
    (mov_r32_imm32_rex_effect_step 0x10000436e 0x41 0xbc (by decide) (by decide) 0x1)
    (mov_r32_imm32_rex_effect_exact 0x10000436e 0x41 0xbc (by decide) (by decide) 0x1)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 12) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 12,.rip]; simp; exact ne) rfl

theorem x4374 (h : CertCursor quotedCode origin s 0x4374) :
    ∃ t, CertCursor quotedCode origin t 0x4377 ∧
      gpr t = setReg (gpr s) 0 ((dword s 12).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x4377
    (mov_r32_r32_rex_effect_step 0x100004374 0x44 0xe0 (by decide) (by decide))
    (mov_r32_r32_rex_effect_exact 0x100004374 0x44 0xe0 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem x4377 (h : CertCursor quotedCode origin s 0x4377) :
    ∃ t, CertCursor quotedCode origin t 0x437b ∧
      gpr t = setReg (gpr s) 4 (gpr s 4 + 0x8) := by
  obtain ⟨t,go,e⟩ := certExec h 0x437b
    (add_r64_imm8_effect_step 0x100004377 0x48 0xc4 0x8 (by decide) (by decide) (by decide))
    (add_r64_imm8_effect_exact 0x100004377 0x48 0xc4 0x8 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 4) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 4,.flags,.rip]; simp; exact ne) rfl

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked.Quote
