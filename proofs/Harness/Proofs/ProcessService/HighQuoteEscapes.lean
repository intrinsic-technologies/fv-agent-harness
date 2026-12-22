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

theorem x4186 (h : CertCursor quotedCode origin s 0x4186) :
    ∃ t, CertCursor quotedCode origin t 0x4188 ∧
      gpr t = gpr s ∧
      cond t 4 = (dword s 0 == 0) := by
  obtain ⟨t,go,e⟩ := certExec h 0x4188
    (test_r32_r32_effect_step 0x100004186 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x100004186 0xc0 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((dword s 0 &&& dword s 0) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,f,BitVec.and_self]

theorem x4188 [DataModel σ] (h : CertCursor quotedCode origin s 0x4188) :
    ∃ t, CertCursor quotedCode origin t (if cond s 4 then 0x4374 else 0x418e) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 4 then 0x4374 else 0x418e)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100004188)
      (jcc_rel32_effect_step 0x100004188 4 0x1e6) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100004188)
      (jcc_rel32_effect_exact 0x100004188 4 0x1e6) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x4374 else pcAt 0x418e) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x418e [DataModel σ] (h : CertCursor quotedCode origin s 0x418e) (rd : DataReadable s (gpr s 5 + (-44#64)) 4) :
    ∃ t, CertCursor quotedCode origin t 0x4192 ∧
      gpr t = setReg (gpr s) 14 ((memLoad s.external (gpr s 5 + (-44#64)) 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x4192
    (mov_r32_m32_effect_step_data 0x10000418e 0x44 (by decide) 6 (.base 5 (.d8 0xd4)) (by decide) (by decide) (by decide))
    (mov_r32_m32_effect_exact_data 0x10000418e 0x44 (by decide) 6 (.base 5 (.d8 0xd4)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 14) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 14,.rip]; simp; exact ne) rfl

theorem x4192 (h : CertCursor quotedCode origin s 0x4192) :
    ∃ t, CertCursor quotedCode origin t 0x4195 ∧
      gpr t = gpr s ∧
      cond t 4 = (dword s 14 == 0) := by
  obtain ⟨t,go,e⟩ := certExec h 0x4195
    (test_r32_r32_rex_effect_step 0x100004192 0x45 0xf6 (by decide) (by decide))
    (test_r32_r32_rex_effect_exact 0x100004192 0x45 0xf6 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((dword s 14 &&& dword s 14) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,f,BitVec.and_self]

theorem x4195 [DataModel σ] (h : CertCursor quotedCode origin s 0x4195) :
    ∃ t, CertCursor quotedCode origin t (if cond s 4 then 0x4374 else 0x419b) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 4 then 0x4374 else 0x419b)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100004195)
      (jcc_rel32_effect_step 0x100004195 4 0x1d9) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100004195)
      (jcc_rel32_effect_exact 0x100004195 4 0x1d9) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x4374 else pcAt 0x419b) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x419b (h : CertCursor quotedCode origin s 0x419b) :
    ∃ t, CertCursor quotedCode origin t 0x419e ∧
      gpr t = setReg (gpr s) 0 ((dword s 14).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x419e
    (mov_r32_r32_rex_effect_step 0x10000419b 0x44 0xf0 (by decide) (by decide))
    (mov_r32_r32_rex_effect_exact 0x10000419b 0x44 0xf0 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem x419e (h : CertCursor quotedCode origin s 0x419e) :
    ∃ t, CertCursor quotedCode origin t 0x41a3 ∧
      gpr t = setReg (gpr s) 0 ((dword s 0 &&& 0xfffffc00).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x41a3
    (and_eax_imm32_effect_step 0x10000419e 0xfffffc00)
    (and_eax_imm32_effect_exact 0x10000419e 0xfffffc00)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem x41a3 (h : CertCursor quotedCode origin s 0x41a3) :
    ∃ t, CertCursor quotedCode origin t 0x41a8 ∧
      gpr t = gpr s ∧
      cond t 4 = (dword s 0 == (0xd800 : BitVec 32)) := by
  obtain ⟨t,go,e⟩ := certExec h 0x41a8
    (cmp_eax_imm32_effect_step 0x1000041a3 0xd800)
    (cmp_eax_imm32_effect_exact 0x1000041a3 0xd800)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 0) ((0xd800 : BitVec 32)) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF]

theorem x41a8 [DataModel σ] (h : CertCursor quotedCode origin s 0x41a8) :
    ∃ t, CertCursor quotedCode origin t (if cond s 4 then 0x4241 else 0x41ae) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 4 then 0x4241 else 0x41ae)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000041a8)
      (jcc_rel32_effect_step 0x1000041a8 4 0x93) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000041a8)
      (jcc_rel32_effect_exact 0x1000041a8 4 0x93) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x4241 else pcAt 0x41ae) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x41ae (h : CertCursor quotedCode origin s 0x41ae) :
    ∃ t, CertCursor quotedCode origin t 0x41b3 ∧
      gpr t = gpr s ∧
      cond t 4 = (dword s 0 == (0xdc00 : BitVec 32)) := by
  obtain ⟨t,go,e⟩ := certExec h 0x41b3
    (cmp_eax_imm32_effect_step 0x1000041ae 0xdc00)
    (cmp_eax_imm32_effect_exact 0x1000041ae 0xdc00)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 0) ((0xdc00 : BitVec 32)) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF]

theorem x41b3 (h : CertCursor quotedCode origin s 0x41b3) :
    ∃ t, CertCursor quotedCode origin t 0x41bd ∧
      gpr t = setReg (gpr s) 7 (0x400000000002001) ∧ cond t 4 = cond s 4 := by
  obtain ⟨t,go,e⟩ := certExec h 0x41bd
    (mov_r64_imm64_effect_step 0x1000041b3 0x48 0xbf (by decide) (by decide) 0x400000000002001)
    (mov_r64_imm64_effect_exact 0x1000041b3 0x48 0xbf (by decide) (by decide) 0x400000000002001)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · refine written (t := t) (s := s) (d := 7) e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl
  · have f : CoreTransfer.status t = CoreTransfer.status s :=
      e.agrees.agree .flags (by change _ ∉ [Component.reg 7,.rip]; decide) rfl
    rw [CoreTransfer.cond,CoreTransfer.cond,f]

theorem x41bd (h : CertCursor quotedCode origin s 0x41bd) :
    ∃ t, CertCursor quotedCode origin t 0x41c2 ∧
      gpr t = setReg (gpr s) 1 (((0xe0 : BitVec 32)).setWidth 64) ∧ cond t 4 = cond s 4 := by
  obtain ⟨t,go,e⟩ := certExec h 0x41c2
    (mov_r32_imm32_effect_step 0x1000041bd 0xb9 (by decide) 0xe0)
    (mov_r32_imm32_effect_exact 0x1000041bd 0xb9 (by decide) 0xe0)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · refine written (t := t) (s := s) (d := 1) e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl
  · have f : CoreTransfer.status t = CoreTransfer.status s :=
      e.agrees.agree .flags (by change _ ∉ [Component.reg 1,.rip]; decide) rfl
    rw [CoreTransfer.cond,CoreTransfer.cond,f]

theorem x41c2 [DataModel σ] (h : CertCursor quotedCode origin s 0x41c2) :
    ∃ t, CertCursor quotedCode origin t (if cond s 4 then 0x4374 else 0x41c8) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 4 then 0x4374 else 0x41c8)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000041c2)
      (jcc_rel32_effect_step 0x1000041c2 4 0x1ac) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000041c2)
      (jcc_rel32_effect_exact 0x1000041c2 4 0x1ac) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x4374 else pcAt 0x41c8) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x41c8 (h : CertCursor quotedCode origin s 0x41c8) :
    ∃ t, CertCursor quotedCode origin t 0x41cb ∧
      gpr t = setReg (gpr s) 6 (gpr s 15) := by
  obtain ⟨t,go,e⟩ := certExec h 0x41cb
    (mov_r64_r64_effect_step 0x1000041c8 0x4c 0xfe (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x1000041c8 0x4c 0xfe (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem x41cb (h : CertCursor quotedCode origin s 0x41cb) :
    ∃ t, CertCursor quotedCode origin t 0x41d2 ∧
      gpr t = gpr s ∧
      cond t 3 = !decide ((dword s 14).toNat < ((0x10000 : BitVec 32)).toNat) := by
  obtain ⟨t,go,e⟩ := certExec h 0x41d2
    (cmp_r32_imm32_rex_effect_step 0x1000041cb 0x41 0xfe 0x10000 (by decide) (by decide) (by decide))
    (cmp_r32_imm32_rex_effect_exact 0x1000041cb 0x41 0xfe 0x10000 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 14) ((0x10000 : BitVec 32)) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_3,f,Refine.cmpSpec_CF]

theorem x41d2 [DataModel σ] (h : CertCursor quotedCode origin s 0x41d2) :
    ∃ t, CertCursor quotedCode origin t (if cond s 3 then 0x42ce else 0x41d8) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 3 then 0x42ce else 0x41d8)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000041d2)
      (jcc_rel32_effect_step 0x1000041d2 3 0xf6) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000041d2)
      (jcc_rel32_effect_exact 0x1000041d2 3 0xf6) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 3 then pcAt 0x42ce else pcAt 0x41d8) = _; cases cond s 3 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x41d8 [DataModel σ] [StackModel σ] (h : CertCursor quotedCode origin s 0x41d8) :
    ∃ t, CertCursor quotedCode origin t 0x42e1 ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h 0x42e1
    (jmp_rel32_effect_step_data 0x1000041d8 0x104 (Nat.lt_of_lt_of_le (by decide) h.wide))
    (jmp_rel32_effect_exact_data 0x1000041d8 0x104 (Nat.lt_of_lt_of_le (by decide) h.wide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x41dd (h : CertCursor quotedCode origin s 0x41dd) :
    ∃ t, CertCursor quotedCode origin t 0x41e1 ∧
      gpr t = setReg (gpr s) 0 (((gpr s 14 + (-34#64)).setWidth 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x41e1
    (lea_r32_rex_effect_step 0x1000041dd 0x41 (by decide) 0 (.base 14 (.d8 0xde)) (by decide) (by decide) (by decide))
    (lea_r32_rex_effect_exact 0x1000041dd 0x41 (by decide) 0 (.base 14 (.d8 0xde)) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem x41e1 (h : CertCursor quotedCode origin s 0x41e1) :
    ∃ t, CertCursor quotedCode origin t 0x41e4 ∧
      gpr t = gpr s ∧
      cond t 7 = !decide ((dword s 0).toNat ≤ ((0x3a : BitVec 32)).toNat) := by
  obtain ⟨t,go,e⟩ := certExec h 0x41e4
    (cmp_r32_imm8_effect_step 0x1000041e1 0xf8 0x3a (by decide) (by decide))
    (cmp_r32_imm8_effect_exact 0x1000041e1 0xf8 0x3a (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 0) ((0x3a : BitVec 32)) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_7,f,Refine.cmpSpec_CF,cmpSpec_ZF,Refine.toNat_lt_or_beq]

theorem x41e4 [DataModel σ] (h : CertCursor quotedCode origin s 0x41e4) :
    ∃ t, CertCursor quotedCode origin t (if cond s 7 then 0x41f0 else 0x41e6) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 7 then 0x41f0 else 0x41e6)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000041e4)
      (jcc_rel8_effect_step 0x1000041e4 7 0xa) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000041e4)
      (jcc_rel8_effect_exact 0x1000041e4 7 0xa) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 7 then pcAt 0x41f0 else pcAt 0x41e6) = _; cases cond s 7 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x41e6 (h : CertCursor quotedCode origin s 0x41e6) :
    ∃ t, CertCursor quotedCode origin t 0x41ea ∧
      gpr t = gpr s ∧
      cond t 2 = (gpr s 7).getLsbD (bitOffset (gpr s 0)) := by
  obtain ⟨t,go,e⟩ := certExec h 0x41ea
    (bt_r64_r64_effect_step 0x1000041e6 0x48 (by decide) 0xc7 (by decide))
    (bt_r64_r64_effect_exact 0x1000041e6 0x48 (by decide) 0xc7 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · rw [CoreTransfer.cond,condHolds_2]
    exact e.flags.1

theorem x41ea [DataModel σ] (h : CertCursor quotedCode origin s 0x41ea) :
    ∃ t, CertCursor quotedCode origin t (if cond s 2 then 0x434c else 0x41f0) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 2 then 0x434c else 0x41f0)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000041ea)
      (jcc_rel32_effect_step 0x1000041ea 2 0x15c) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000041ea)
      (jcc_rel32_effect_exact 0x1000041ea 2 0x15c) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 2 then pcAt 0x434c else pcAt 0x41f0) = _; cases cond s 2 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x41f0 (h : CertCursor quotedCode origin s 0x41f0) :
    ∃ t, CertCursor quotedCode origin t 0x41f4 ∧
      gpr t = gpr s ∧
      cond t 5 = !(dword s 14 == (0x62 : BitVec 32)) := by
  obtain ⟨t,go,e⟩ := certExec h 0x41f4
    (cmp_r32_imm8_rex_effect_step 0x1000041f0 0x41 0xfe 0x62 (by decide) (by decide) (by decide))
    (cmp_r32_imm8_rex_effect_exact 0x1000041f0 0x41 0xfe 0x62 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 14) ((0x62 : BitVec 32)) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

theorem x41f4 [DataModel σ] (h : CertCursor quotedCode origin s 0x41f4) :
    ∃ t, CertCursor quotedCode origin t (if cond s 5 then 0x4374 else 0x41fa) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 5 then 0x4374 else 0x41fa)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000041f4)
      (jcc_rel32_effect_step 0x1000041f4 5 0x17a) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000041f4)
      (jcc_rel32_effect_exact 0x1000041f4 5 0x17a) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0x4374 else pcAt 0x41fa) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x41fa (h : CertCursor quotedCode origin s 0x41fa) :
    ∃ t, CertCursor quotedCode origin t 0x4200 ∧
      gpr t = setReg (gpr s) 14 (((0x8 : BitVec 32)).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x4200
    (mov_r32_imm32_rex_effect_step 0x1000041fa 0x41 0xbe (by decide) (by decide) 0x8)
    (mov_r32_imm32_rex_effect_exact 0x1000041fa 0x41 0xbe (by decide) (by decide) 0x8)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 14) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 14,.rip]; simp; exact ne) rfl

theorem x4200 [DataModel σ] [StackModel σ] (h : CertCursor quotedCode origin s 0x4200) :
    ∃ t, CertCursor quotedCode origin t 0x434c ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h 0x434c
    (jmp_rel32_effect_step_data 0x100004200 0x147 (Nat.lt_of_lt_of_le (by decide) h.wide))
    (jmp_rel32_effect_exact_data 0x100004200 0x147 (Nat.lt_of_lt_of_le (by decide) h.wide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x4205 (h : CertCursor quotedCode origin s 0x4205) :
    ∃ t, CertCursor quotedCode origin t 0x4209 ∧
      gpr t = gpr s ∧
      cond t 4 = (dword s 14 == (0x66 : BitVec 32)) := by
  obtain ⟨t,go,e⟩ := certExec h 0x4209
    (cmp_r32_imm8_rex_effect_step 0x100004205 0x41 0xfe 0x66 (by decide) (by decide) (by decide))
    (cmp_r32_imm8_rex_effect_exact 0x100004205 0x41 0xfe 0x66 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 14) ((0x66 : BitVec 32)) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF]

theorem x4209 [DataModel σ] (h : CertCursor quotedCode origin s 0x4209) :
    ∃ t, CertCursor quotedCode origin t (if cond s 4 then 0x4236 else 0x420b) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 4 then 0x4236 else 0x420b)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100004209)
      (jcc_rel8_effect_step 0x100004209 4 0x2b) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100004209)
      (jcc_rel8_effect_exact 0x100004209 4 0x2b) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x4236 else pcAt 0x420b) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x420b (h : CertCursor quotedCode origin s 0x420b) :
    ∃ t, CertCursor quotedCode origin t 0x420f ∧
      gpr t = gpr s ∧
      cond t 5 = !(dword s 14 == (0x6e : BitVec 32)) := by
  obtain ⟨t,go,e⟩ := certExec h 0x420f
    (cmp_r32_imm8_rex_effect_step 0x10000420b 0x41 0xfe 0x6e (by decide) (by decide) (by decide))
    (cmp_r32_imm8_rex_effect_exact 0x10000420b 0x41 0xfe 0x6e (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 14) ((0x6e : BitVec 32)) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

theorem x420f [DataModel σ] (h : CertCursor quotedCode origin s 0x420f) :
    ∃ t, CertCursor quotedCode origin t (if cond s 5 then 0x4374 else 0x4215) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 5 then 0x4374 else 0x4215)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000420f)
      (jcc_rel32_effect_step 0x10000420f 5 0x15f) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000420f)
      (jcc_rel32_effect_exact 0x10000420f 5 0x15f) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0x4374 else pcAt 0x4215) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x4215 (h : CertCursor quotedCode origin s 0x4215) :
    ∃ t, CertCursor quotedCode origin t 0x421b ∧
      gpr t = setReg (gpr s) 14 (((0xa : BitVec 32)).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x421b
    (mov_r32_imm32_rex_effect_step 0x100004215 0x41 0xbe (by decide) (by decide) 0xa)
    (mov_r32_imm32_rex_effect_exact 0x100004215 0x41 0xbe (by decide) (by decide) 0xa)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 14) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 14,.rip]; simp; exact ne) rfl

theorem x421b [DataModel σ] [StackModel σ] (h : CertCursor quotedCode origin s 0x421b) :
    ∃ t, CertCursor quotedCode origin t 0x434c ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h 0x434c
    (jmp_rel32_effect_step_data 0x10000421b 0x12c (Nat.lt_of_lt_of_le (by decide) h.wide))
    (jmp_rel32_effect_exact_data 0x10000421b 0x12c (Nat.lt_of_lt_of_le (by decide) h.wide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x4220 (h : CertCursor quotedCode origin s 0x4220) :
    ∃ t, CertCursor quotedCode origin t 0x4226 ∧
      gpr t = setReg (gpr s) 14 (((0x9 : BitVec 32)).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x4226
    (mov_r32_imm32_rex_effect_step 0x100004220 0x41 0xbe (by decide) (by decide) 0x9)
    (mov_r32_imm32_rex_effect_exact 0x100004220 0x41 0xbe (by decide) (by decide) 0x9)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 14) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 14,.rip]; simp; exact ne) rfl

theorem x4226 [DataModel σ] [StackModel σ] (h : CertCursor quotedCode origin s 0x4226) :
    ∃ t, CertCursor quotedCode origin t 0x434c ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h 0x434c
    (jmp_rel32_effect_step_data 0x100004226 0x121 (Nat.lt_of_lt_of_le (by decide) h.wide))
    (jmp_rel32_effect_exact_data 0x100004226 0x121 (Nat.lt_of_lt_of_le (by decide) h.wide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x422b (h : CertCursor quotedCode origin s 0x422b) :
    ∃ t, CertCursor quotedCode origin t 0x4231 ∧
      gpr t = setReg (gpr s) 14 (((0xd : BitVec 32)).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x4231
    (mov_r32_imm32_rex_effect_step 0x10000422b 0x41 0xbe (by decide) (by decide) 0xd)
    (mov_r32_imm32_rex_effect_exact 0x10000422b 0x41 0xbe (by decide) (by decide) 0xd)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 14) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 14,.rip]; simp; exact ne) rfl

theorem x4231 [DataModel σ] [StackModel σ] (h : CertCursor quotedCode origin s 0x4231) :
    ∃ t, CertCursor quotedCode origin t 0x434c ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h 0x434c
    (jmp_rel32_effect_step_data 0x100004231 0x116 (Nat.lt_of_lt_of_le (by decide) h.wide))
    (jmp_rel32_effect_exact_data 0x100004231 0x116 (Nat.lt_of_lt_of_le (by decide) h.wide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x4236 (h : CertCursor quotedCode origin s 0x4236) :
    ∃ t, CertCursor quotedCode origin t 0x423c ∧
      gpr t = setReg (gpr s) 14 (((0xc : BitVec 32)).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x423c
    (mov_r32_imm32_rex_effect_step 0x100004236 0x41 0xbe (by decide) (by decide) 0xc)
    (mov_r32_imm32_rex_effect_exact 0x100004236 0x41 0xbe (by decide) (by decide) 0xc)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 14) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 14,.rip]; simp; exact ne) rfl

theorem x423c [DataModel σ] [StackModel σ] (h : CertCursor quotedCode origin s 0x423c) :
    ∃ t, CertCursor quotedCode origin t 0x434c ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h 0x434c
    (jmp_rel32_effect_step_data 0x10000423c 0x10b (Nat.lt_of_lt_of_le (by decide) h.wide))
    (jmp_rel32_effect_exact_data 0x10000423c 0x10b (Nat.lt_of_lt_of_le (by decide) h.wide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x4241 [DataModel σ] (h : CertCursor quotedCode origin s 0x4241) (rd : DataReadable s (gpr s 3 + 0x8) 8) :
    ∃ t, CertCursor quotedCode origin t 0x4245 ∧
      gpr t = setReg (gpr s) 0 (memLoad s.external (gpr s 3 + 0x8) 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x4245
    (mov_r64_m64_effect_step_data 0x100004241 0x48 (by decide) 0 (.base 3 (.d8 0x8)) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x100004241 0x48 (by decide) 0 (.base 3 (.d8 0x8)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem x4245 [DataModel σ] (h : CertCursor quotedCode origin s 0x4245) (rd : DataReadable s (gpr s 3 + 0x10) 8) :
    ∃ t, CertCursor quotedCode origin t 0x4249 ∧
      gpr t = setReg (gpr s) 1 (memLoad s.external (gpr s 3 + 0x10) 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x4249
    (mov_r64_m64_effect_step_data 0x100004245 0x48 (by decide) 1 (.base 3 (.d8 0x10)) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x100004245 0x48 (by decide) 1 (.base 3 (.d8 0x10)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem x4249 (h : CertCursor quotedCode origin s 0x4249) :
    ∃ t, CertCursor quotedCode origin t 0x424c ∧
      gpr t = gpr s ∧
      cond t 4 = (gpr s 0 == gpr s 1) := by
  obtain ⟨t,go,e⟩ := certExec h 0x424c
    (cmp_r64_r64_effect_step 0x100004249 0x48 0xc8 (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x100004249 0x48 0xc8 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (gpr s 0) (gpr s 1) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF]

theorem x424c [DataModel σ] (h : CertCursor quotedCode origin s 0x424c) :
    ∃ t, CertCursor quotedCode origin t (if cond s 4 then 0x4374 else 0x4252) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 4 then 0x4374 else 0x4252)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000424c)
      (jcc_rel32_effect_step 0x10000424c 4 0x122) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000424c)
      (jcc_rel32_effect_exact 0x10000424c 4 0x122) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x4374 else pcAt 0x4252) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x4252 [DataModel σ] (h : CertCursor quotedCode origin s 0x4252) (rd : DataReadable s (gpr s 0 + 0) 1) :
    ∃ t, CertCursor quotedCode origin t 0x4255 ∧
      gpr t = gpr s ∧
      cond t 5 = !(memLoad s.external (gpr s 0 + 0) 8 == (0x5c : BitVec 8)) := by
  obtain ⟨t,go,e⟩ := certExec h 0x4255
    (cmp_m8_imm8_effect_step_data 0x100004252 (.base 0 .none) (by decide) (by decide) (by decide) 0x5c)
    (cmp_m8_imm8_effect_exact_data 0x100004252 (.base 0 .none) (by decide) (by decide) (by decide) 0x5c)
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (memLoad s.external (gpr s 0 + 0) 8) ((0x5c : BitVec 8)) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

theorem x4255 [DataModel σ] (h : CertCursor quotedCode origin s 0x4255) :
    ∃ t, CertCursor quotedCode origin t (if cond s 5 then 0x4374 else 0x425b) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 5 then 0x4374 else 0x425b)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100004255)
      (jcc_rel32_effect_step 0x100004255 5 0x119) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100004255)
      (jcc_rel32_effect_exact 0x100004255 5 0x119) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0x4374 else pcAt 0x425b) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x425b (h : CertCursor quotedCode origin s 0x425b) :
    ∃ t, CertCursor quotedCode origin t 0x425f ∧
      gpr t = setReg (gpr s) 2 ((gpr s 0 + 0x1)) := by
  obtain ⟨t,go,e⟩ := certExec h 0x425f
    (lea_r64_effect_step 0x10000425b 0x48 (by decide) 2 (.base 0 (.d8 0x1)) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x10000425b 0x48 (by decide) 2 (.base 0 (.d8 0x1)) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem x425f [DataModel σ] (h : Binary.Site quotedCode s 0x425f)
    (w : DataWritable s (gpr s 3 + 0x8) 8) :
    ∃ t, Checked.PutBlock s t 0x4263 (gpr s 3 + 0x8) (gpr s 2) := by
  refine Checked.putBlock (n := 64) h 0x4263 w (gpr s 2)
    (mov_m64_r64_effect_step_data 0x10000425f 0x48 (by decide) 2 (.base 3 (.d8 0x8)) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x10000425f 0x48 (by decide) 2 (.base 3 (.d8 0x8)) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM64R64Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM64R64Effect]) rfl)

theorem x4263 (h : CertCursor quotedCode origin s 0x4263) :
    ∃ t, CertCursor quotedCode origin t 0x4266 ∧
      gpr t = gpr s ∧
      cond t 4 = (gpr s 2 == gpr s 1) := by
  obtain ⟨t,go,e⟩ := certExec h 0x4266
    (cmp_r64_r64_effect_step 0x100004263 0x48 0xca (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x100004263 0x48 0xca (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (gpr s 2) (gpr s 1) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF]

theorem x4266 [DataModel σ] (h : CertCursor quotedCode origin s 0x4266) :
    ∃ t, CertCursor quotedCode origin t (if cond s 4 then 0x4374 else 0x426c) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 4 then 0x4374 else 0x426c)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100004266)
      (jcc_rel32_effect_step 0x100004266 4 0x108) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100004266)
      (jcc_rel32_effect_exact 0x100004266 4 0x108) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x4374 else pcAt 0x426c) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x426c [DataModel σ] (h : CertCursor quotedCode origin s 0x426c) (rd : DataReadable s (gpr s 2 + 0) 1) :
    ∃ t, CertCursor quotedCode origin t 0x426f ∧
      gpr t = gpr s ∧
      cond t 5 = !(memLoad s.external (gpr s 2 + 0) 8 == (0x75 : BitVec 8)) := by
  obtain ⟨t,go,e⟩ := certExec h 0x426f
    (cmp_m8_imm8_effect_step_data 0x10000426c (.base 2 .none) (by decide) (by decide) (by decide) 0x75)
    (cmp_m8_imm8_effect_exact_data 0x10000426c (.base 2 .none) (by decide) (by decide) (by decide) 0x75)
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (memLoad s.external (gpr s 2 + 0) 8) ((0x75 : BitVec 8)) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

theorem x426f [DataModel σ] (h : CertCursor quotedCode origin s 0x426f) :
    ∃ t, CertCursor quotedCode origin t (if cond s 5 then 0x4374 else 0x4275) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 5 then 0x4374 else 0x4275)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000426f)
      (jcc_rel32_effect_step 0x10000426f 5 0xff) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000426f)
      (jcc_rel32_effect_exact 0x10000426f 5 0xff) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0x4374 else pcAt 0x4275) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x4275 (h : CertCursor quotedCode origin s 0x4275) :
    ∃ t, CertCursor quotedCode origin t 0x4279 ∧
      gpr t = setReg (gpr s) 0 (gpr s 0 + 0x2) := by
  obtain ⟨t,go,e⟩ := certExec h 0x4279
    (add_r64_imm8_effect_step 0x100004275 0x48 0xc0 0x2 (by decide) (by decide) (by decide))
    (add_r64_imm8_effect_exact 0x100004275 0x48 0xc0 0x2 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem x4279 [DataModel σ] (h : Binary.Site quotedCode s 0x4279)
    (w : DataWritable s (gpr s 3 + 0x8) 8) :
    ∃ t, Checked.PutBlock s t 0x427d (gpr s 3 + 0x8) (gpr s 0) := by
  refine Checked.putBlock (n := 64) h 0x427d w (gpr s 0)
    (mov_m64_r64_effect_step_data 0x100004279 0x48 (by decide) 0 (.base 3 (.d8 0x8)) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x100004279 0x48 (by decide) 0 (.base 3 (.d8 0x8)) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM64R64Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM64R64Effect]) rfl)

theorem x427d (h : CertCursor quotedCode origin s 0x427d) :
    ∃ t, CertCursor quotedCode origin t 0x4280 ∧
      gpr t = setReg (gpr s) 7 (gpr s 3) := by
  obtain ⟨t,go,e⟩ := certExec h 0x4280
    (mov_r64_r64_effect_step 0x10000427d 0x48 0xdf (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x10000427d 0x48 0xdf (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem x4280 (h : CertCursor quotedCode origin s 0x4280) :
    ∃ t, CertCursor quotedCode origin t 0x4284 ∧
      gpr t = setReg (gpr s) 6 ((gpr s 5 + (-48#64))) := by
  obtain ⟨t,go,e⟩ := certExec h 0x4284
    (lea_r64_effect_step 0x100004280 0x48 (by decide) 6 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100004280 0x48 (by decide) 6 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem x4284 [DataModel σ] [StackModel σ] (h : Binary.Site quotedCode s 0x4284)
    (w : DataWritable s (pushAddr s) 8) : ∃ t, Pushed s t 0x4386 (pcAt 0x4289) ∧ CertStep s t :=
  Checked.direct h w 0x4386 0x4289 0xfd rfl rfl rfl rfl (by decide)

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked.Quote
