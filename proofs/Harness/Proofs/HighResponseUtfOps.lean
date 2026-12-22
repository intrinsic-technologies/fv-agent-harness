import Harness.Proofs.HighResponseFrame

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000

namespace JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked.Validation
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open _root_.JobChannel.Harness
open Transport

open Decode.Utf

variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u origin : X86.State σ}

theorem at3096 (h : CertCursor code origin s 0x3096) :
    ∃ t, CertCursor code origin t 0x3099 ∧
      gpr t = setReg (gpr s) 11 ((dword s 3).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3099
    (mov_r32_r32_rex_effect_step 0x100003096 0x41 0xdb (by decide) (by decide))
    (mov_r32_r32_rex_effect_exact 0x100003096 0x41 0xdb (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 11) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 11,.rip]; simp; exact ne) rfl

theorem at3099 (h : CertCursor code origin s 0x3099) :
    ∃ t, CertCursor code origin t 0x309e ∧
      gpr t = setReg (gpr s) 0 (((0x1 : BitVec 32)).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x309e
    (mov_r32_imm32_effect_step 0x100003099 0xb8 (by decide) 0x1)
    (mov_r32_imm32_effect_exact 0x100003099 0xb8 (by decide) 0x1)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem at309e (h : CertCursor code origin s 0x309e) :
    ∃ t, CertCursor code origin t 0x30a1 ∧
      gpr t = setReg (gpr s) 15 ((dword s 15 ^^^ dword s 15).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x30a1
    (xor_r32_r32_rex_effect_step 0x10000309e 0x45 0xff (by decide) (by decide))
    (xor_r32_r32_rex_effect_exact 0x10000309e 0x45 0xff (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 15) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 15,.flags,.rip]; simp; exact ne) rfl

theorem at30a1 (h : CertCursor code origin s 0x30a1) :
    ∃ t, CertCursor code origin t 0x30a4 ∧
      gpr t = setReg (gpr s) 6 (gpr s 14) := by
  obtain ⟨t,go,e⟩ := certExec h 0x30a4
    (mov_r64_r64_effect_step 0x1000030a1 0x4c 0xf6 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x1000030a1 0x4c 0xf6 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem at30a4 (h : CertCursor code origin s 0x30a4) :
    ∃ t, CertCursor code origin t 0x30a7 ∧
      gpr t = setReg (gpr s) 10 ((dword s 3).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x30a7
    (mov_r32_r32_rex_effect_step 0x1000030a4 0x41 0xda (by decide) (by decide))
    (mov_r32_r32_rex_effect_exact 0x1000030a4 0x41 0xda (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 10) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 10,.rip]; simp; exact ne) rfl

theorem at30a7 [DataModel σ] (h : CertCursor code origin s 0x30a7)
    (read : DataReadable s (gpr s 6 + 0) 1) :
    ∃ t, CertCursor code origin t 0x30aa ∧
      gpr t = setReg (gpr s) 7 ((memLoad s.external (gpr s 6 + 0) 8).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x30aa
    (movzx_r32_m8_effect_step_data 0x1000030a7 7 (.base 6 .none) (by decide) (by decide) (by decide))
    (movzx_r32_m8_effect_exact_data 0x1000030a7 7 (.base 6 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,read⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem at30aa (h : CertCursor code origin s 0x30aa) :
    ∃ t, CertCursor code origin t 0x30ac ∧
      gpr t = gpr s ∧
      cond t 4 = (dword s 7 == 0) := by
  obtain ⟨t,go,e⟩ := certExec h 0x30ac
    (test_r32_r32_effect_step 0x1000030aa 0xff (by decide))
    (test_r32_r32_effect_exact 0x1000030aa 0xff (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have z : (CoreTransfer.status t).ZF = ((dword s 7 &&& dword s 7) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,z,BitVec.and_self]

theorem at30ac [DataModel σ] (h : CertCursor code origin s 0x30ac) :
    ∃ t, CertCursor code origin t (if cond s 4 then 0x3fa9 else 0x30b2) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 4 then 0x3fa9 else 0x30b2)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000030ac)
      (jcc_rel32_effect_step 0x1000030ac 4 0xef7) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000030ac)
      (jcc_rel32_effect_exact 0x1000030ac 4 0xef7) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x3fa9 else pcAt 0x30b2) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem at30b2 (h : CertCursor code origin s 0x30b2) :
    ∃ t, CertCursor code origin t 0x30b6 ∧
      gpr t = setReg (gpr s) 2 ((gpr s 6 + 0x1)) := by
  obtain ⟨t,go,e⟩ := certExec h 0x30b6
    (lea_r64_effect_step 0x1000030b2 0x48 (by decide) 2 (.base 6 (.d8 0x1)) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x1000030b2 0x48 (by decide) 2 (.base 6 (.d8 0x1)) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem at30b6 (h : CertCursor code origin s 0x30b6) :
    ∃ t, CertCursor code origin t 0x30b9 ∧
      gpr t = setReg (gpr s) 10 ((dword s 10 - 1).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x30b9
    (dec_r32_rex_effect_step 0x1000030b6 0x41 0xca (by decide) (by decide) (by decide))
    (dec_r32_rex_effect_exact 0x1000030b6 0x41 0xca (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 10) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 10,.flags,.rip]; simp; exact ne) rfl

theorem at30b9 (h : CertCursor code origin s 0x30b9) :
    ∃ t, CertCursor code origin t 0x30bc ∧
      gpr t = gpr s ∧
      cond t 9 = !(octet s 7).msb := by
  obtain ⟨t,go,e⟩ := certExec h 0x30bc
    (test_r8_r8_rex_effect_step 0x1000030b9 0x40 0xff (by decide) (by decide))
    (test_r8_r8_rex_effect_exact 0x1000030b9 0x40 0xff (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have z : (CoreTransfer.status t).SF = (octet s 7 &&& octet s 7).msb := e.flags.2.2.2.2.1
    rw [CoreTransfer.cond,condHolds_9,z,BitVec.and_self]

theorem at30bc [DataModel σ] (h : CertCursor code origin s 0x30bc) :
    ∃ t, CertCursor code origin t (if cond s 9 then 0x3167 else 0x30c2) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 9 then 0x3167 else 0x30c2)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000030bc)
      (jcc_rel32_effect_step 0x1000030bc 9 0xa5) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000030bc)
      (jcc_rel32_effect_exact 0x1000030bc 9 0xa5) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 9 then pcAt 0x3167 else pcAt 0x30c2) = _; cases cond s 9 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem at30c2 (h : CertCursor code origin s 0x30c2) :
    ∃ t, CertCursor code origin t 0x30c6 ∧
      gpr t = setReg (gpr s) 8 ((((gpr s 7 + 11).setWidth 32)).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x30c6
    (lea_r32_rex_effect_step 0x1000030c2 0x44 (by decide) 0 (.base 7 (.d8 0xb)) (by decide) (by decide) (by decide))
    (lea_r32_rex_effect_exact 0x1000030c2 0x44 (by decide) 0 (.base 7 (.d8 0xb)) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 8) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 8,.rip]; simp; exact ne) rfl

theorem at30c6 (h : CertCursor code origin s 0x30c6) :
    ∃ t, CertCursor code origin t 0x30ca ∧
      gpr t = gpr s ∧
      cond t 2 = decide ((octet s 8).toNat < 0xcd) := by
  obtain ⟨t,go,e⟩ := certExec h 0x30ca
    (cmp_r8_imm8_rex_effect_step 0x1000030c6 0x41 0xf8 0xcd (by decide) (by decide) (by decide))
    (cmp_r8_imm8_rex_effect_exact 0x1000030c6 0x41 0xf8 0xcd (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (octet s 8) 0xcd := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_2,f,Refine.cmpSpec_CF]
    rfl

theorem at30ca [DataModel σ] (h : CertCursor code origin s 0x30ca) :
    ∃ t, CertCursor code origin t (if cond s 2 then 0x3fa9 else 0x30d0) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 2 then 0x3fa9 else 0x30d0)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000030ca)
      (jcc_rel32_effect_step 0x1000030ca 2 0xed9) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000030ca)
      (jcc_rel32_effect_exact 0x1000030ca 2 0xed9) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 2 then pcAt 0x3fa9 else pcAt 0x30d0) = _; cases cond s 2 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem at30d0 (h : CertCursor code origin s 0x30d0) :
    ∃ t, CertCursor code origin t 0x30d4 ∧
      gpr t = gpr s ∧
      (CoreTransfer.status t).CF = decide ((octet s 7).toNat < 0xf0) := by
  obtain ⟨t,go,e⟩ := certExec h 0x30d4
    (cmp_r8_imm8_rex_effect_step 0x1000030d0 0x40 0xff 0xf0 (by decide) (by decide) (by decide))
    (cmp_r8_imm8_rex_effect_exact 0x1000030d0 0x40 0xff 0xf0 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (octet s 7) 0xf0 := sameFlags e.flags
    rw [f,Refine.cmpSpec_CF]
    rfl

theorem at30d4 (h : CertCursor code origin s 0x30d4) :
    ∃ t, CertCursor code origin t 0x30da ∧
      gpr t = setReg (gpr s) 8 0x3 ∧
      CoreTransfer.status t = CoreTransfer.status s := by
  obtain ⟨t,go,e⟩ := certExec h 0x30da
    (mov_r32_imm32_rex_effect_step 0x1000030d4 0x41 0xb8 (by decide) (by decide) 0x3)
    (mov_r32_imm32_rex_effect_exact 0x1000030d4 0x41 0xb8 (by decide) (by decide) 0x3)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · refine written (t := t) (s := s) (d := 8) e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 8,.rip]; simp; exact ne) rfl
  · exact e.agrees.agree .flags (by change _ ∉ [Component.reg 8,.rip]; decide) rfl

theorem at30da (h : CertCursor code origin s 0x30da) :
    ∃ t, CertCursor code origin t 0x30de ∧
      gpr t = setReg (gpr s) 8 ((dword s 8 - (0 + BitVec.ofNat 32 (CoreTransfer.status s).CF.toNat)).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x30de
    (X86Proofs.Lift.StepEffect.atFlags fun c => (sbb_r32_imm8_rex_effect_step 0x1000030da 0x41 0xd8 0x0 c (by decide) (by decide) (by decide)))
    (X86Proofs.Lift.StepExact.atFlags fun c => (sbb_r32_imm8_rex_effect_exact 0x1000030da 0x41 0xd8 0x0 c (by decide) (by decide) (by decide)))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 8) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 8,.flags,.rip]; simp; exact ne) rfl

theorem at30de (h : CertCursor code origin s 0x30de) :
    ∃ t, CertCursor code origin t 0x30e2 ∧
      gpr t = gpr s ∧
      cond t 2 = decide ((octet s 7).toNat < 0xe0) := by
  obtain ⟨t,go,e⟩ := certExec h 0x30e2
    (cmp_r8_imm8_rex_effect_step 0x1000030de 0x40 0xff 0xe0 (by decide) (by decide) (by decide))
    (cmp_r8_imm8_rex_effect_exact 0x1000030de 0x40 0xff 0xe0 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (octet s 7) 0xe0 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_2,f,Refine.cmpSpec_CF]
    rfl

theorem at30e2 (h : CertCursor code origin s 0x30e2) :
    ∃ t, CertCursor code origin t 0x30e6 ∧
      gpr t = setReg (gpr s) 8 ((if cond s 2 then dword s 0 else dword s 8).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x30e6
    (X86Proofs.Lift.StepEffect.atFlags fun c => (cmov_r32_r32_rex_effect_step 0x1000030e2 2 0x44 (by decide) 0xc0 (by decide) c))
    (X86Proofs.Lift.StepExact.atFlags fun c => (cmov_r32_r32_rex_effect_exact 0x1000030e2 2 0x44 (by decide) 0xc0 (by decide) c))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 8) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 8,.rip]; simp; exact ne) rfl

theorem at30e6 (h : CertCursor code origin s 0x30e6) :
    ∃ t, CertCursor code origin t 0x30e9 ∧
      gpr t = setReg (gpr s) 10 ((dword s 10 - dword s 8).setWidth 64) ∧
      cond t 2 = decide ((dword s 10).toNat < (dword s 8).toNat) := by
  obtain ⟨t,go,e⟩ := certExec h 0x30e9
    (sub_r32_r32_rex_effect_step 0x1000030e6 0x45 0xc2 (by decide) (by decide))
    (sub_r32_r32_rex_effect_exact 0x1000030e6 0x45 0xc2 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · refine written (t := t) (s := s) (d := 10) e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 10,.flags,.rip]; simp; exact ne) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 10) (dword s 8) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_2,f,Refine.cmpSpec_CF]

theorem at30e9 [DataModel σ] (h : CertCursor code origin s 0x30e9) :
    ∃ t, CertCursor code origin t (if cond s 2 then 0x3fa9 else 0x30ef) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 2 then 0x3fa9 else 0x30ef)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000030e9)
      (jcc_rel32_effect_step 0x1000030e9 2 0xeba) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000030e9)
      (jcc_rel32_effect_exact 0x1000030e9 2 0xeba) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 2 then pcAt 0x3fa9 else pcAt 0x30ef) = _; cases cond s 2 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem at30ef (h : CertCursor code origin s 0x30ef) :
    ∃ t, CertCursor code origin t 0x30f5 ∧
      gpr t = gpr s ∧
      cond t 15 = !decide ((dword s 7).toInt ≤ 0xef) := by
  obtain ⟨t,go,e⟩ := certExec h 0x30f5
    (cmp_r32_imm32_effect_step 0x1000030ef 0xff 0xef (by decide) (by decide))
    (cmp_r32_imm32_effect_exact 0x1000030ef 0xff 0xef (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 7) 0xef := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_15,f,cmpSpec_ZF,Refine.cmpSpec_lt,Refine.beq_or_toInt_lt]
    rfl

theorem at30f5 [DataModel σ] (h : CertCursor code origin s 0x30f5) :
    ∃ t, CertCursor code origin t (if cond s 15 then 0x3111 else 0x30f7) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 15 then 0x3111 else 0x30f7)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000030f5)
      (jcc_rel8_effect_step 0x1000030f5 15 0x1a) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000030f5)
      (jcc_rel8_effect_exact 0x1000030f5 15 0x1a) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 15 then pcAt 0x3111 else pcAt 0x30f7) = _; cases cond s 15 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem at30f7 (h : CertCursor code origin s 0x30f7) :
    ∃ t, CertCursor code origin t 0x30fd ∧
      gpr t = gpr s ∧
      cond t 4 = ((dword s 7) == 0xe0) := by
  obtain ⟨t,go,e⟩ := certExec h 0x30fd
    (cmp_r32_imm32_effect_step 0x1000030f7 0xff 0xe0 (by decide) (by decide))
    (cmp_r32_imm32_effect_exact 0x1000030f7 0xff 0xe0 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 7) 0xe0 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF]

theorem at30fd [DataModel σ] (h : CertCursor code origin s 0x30fd) :
    ∃ t, CertCursor code origin t (if cond s 4 then 0x312b else 0x30ff) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 4 then 0x312b else 0x30ff)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000030fd)
      (jcc_rel8_effect_step 0x1000030fd 4 0x2c) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000030fd)
      (jcc_rel8_effect_exact 0x1000030fd 4 0x2c) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x312b else pcAt 0x30ff) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem at30ff (h : CertCursor code origin s 0x30ff) :
    ∃ t, CertCursor code origin t 0x3105 ∧
      gpr t = gpr s ∧
      cond t 5 = !((dword s 7) == 0xed) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3105
    (cmp_r32_imm32_effect_step 0x1000030ff 0xff 0xed (by decide) (by decide))
    (cmp_r32_imm32_effect_exact 0x1000030ff 0xff 0xed (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 7) 0xed := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

theorem at3105 [DataModel σ] (h : CertCursor code origin s 0x3105) :
    ∃ t, CertCursor code origin t (if cond s 5 then 0x313e else 0x3107) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 5 then 0x313e else 0x3107)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100003105)
      (jcc_rel8_effect_step 0x100003105 5 0x37) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100003105)
      (jcc_rel8_effect_exact 0x100003105 5 0x37) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0x313e else pcAt 0x3107) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem at3107 [DataModel σ] (h : CertCursor code origin s 0x3107)
    (read : DataReadable s (gpr s 2 + 0) 1) :
    ∃ t, CertCursor code origin t 0x310a ∧
      gpr t = gpr s ∧
      cond t 6 = decide ((memLoad s.external (gpr s 2 + 0) 8).toNat ≤ 0x9f) := by
  obtain ⟨t,go,e⟩ := certExec h 0x310a
    (cmp_m8_imm8_effect_step_data 0x100003107 (.base 2 .none) (by decide) (by decide) (by decide) 0x9f)
    (cmp_m8_imm8_effect_exact_data 0x100003107 (.base 2 .none) (by decide) (by decide) (by decide) 0x9f)
    ⟨h.rip,read⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (memLoad s.external (gpr s 2 + 0) 8) 0x9f := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_6,f,Refine.cmpSpec_CF,cmpSpec_ZF,Refine.toNat_lt_or_beq]
    rfl

theorem at310a [DataModel σ] (h : CertCursor code origin s 0x310a) :
    ∃ t, CertCursor code origin t (if cond s 6 then 0x313e else 0x310c) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 6 then 0x313e else 0x310c)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000310a)
      (jcc_rel8_effect_step 0x10000310a 6 0x32) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000310a)
      (jcc_rel8_effect_exact 0x10000310a 6 0x32) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 6 then pcAt 0x313e else pcAt 0x310c) = _; cases cond s 6 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem at310c [DataModel σ] [StackModel σ] (h : CertCursor code origin s 0x310c) :
    ∃ t, CertCursor code origin t 0x3fa9 ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h 0x3fa9
    (jmp_rel32_effect_step_data 0x10000310c 0xe98 (Nat.lt_of_lt_of_le (by decide) h.wide))
    (jmp_rel32_effect_exact_data 0x10000310c 0xe98 (Nat.lt_of_lt_of_le (by decide) h.wide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem at3111 (h : CertCursor code origin s 0x3111) :
    ∃ t, CertCursor code origin t 0x3117 ∧
      gpr t = gpr s ∧
      cond t 4 = ((dword s 7) == 0xf0) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3117
    (cmp_r32_imm32_effect_step 0x100003111 0xff 0xf0 (by decide) (by decide))
    (cmp_r32_imm32_effect_exact 0x100003111 0xff 0xf0 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 7) 0xf0 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF]

theorem at3117 [DataModel σ] (h : CertCursor code origin s 0x3117) :
    ∃ t, CertCursor code origin t (if cond s 4 then 0x3135 else 0x3119) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 4 then 0x3135 else 0x3119)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100003117)
      (jcc_rel8_effect_step 0x100003117 4 0x1c) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100003117)
      (jcc_rel8_effect_exact 0x100003117 4 0x1c) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x3135 else pcAt 0x3119) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem at3119 (h : CertCursor code origin s 0x3119) :
    ∃ t, CertCursor code origin t 0x311f ∧
      gpr t = gpr s ∧
      cond t 5 = !((dword s 7) == 0xf4) := by
  obtain ⟨t,go,e⟩ := certExec h 0x311f
    (cmp_r32_imm32_effect_step 0x100003119 0xff 0xf4 (by decide) (by decide))
    (cmp_r32_imm32_effect_exact 0x100003119 0xff 0xf4 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 7) 0xf4 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

theorem at311f [DataModel σ] (h : CertCursor code origin s 0x311f) :
    ∃ t, CertCursor code origin t (if cond s 5 then 0x313e else 0x3121) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 5 then 0x313e else 0x3121)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000311f)
      (jcc_rel8_effect_step 0x10000311f 5 0x1d) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000311f)
      (jcc_rel8_effect_exact 0x10000311f 5 0x1d) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0x313e else pcAt 0x3121) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem at3121 [DataModel σ] (h : CertCursor code origin s 0x3121)
    (read : DataReadable s (gpr s 2 + 0) 1) :
    ∃ t, CertCursor code origin t 0x3124 ∧
      gpr t = gpr s ∧
      cond t 6 = decide ((memLoad s.external (gpr s 2 + 0) 8).toNat ≤ 0x8f) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3124
    (cmp_m8_imm8_effect_step_data 0x100003121 (.base 2 .none) (by decide) (by decide) (by decide) 0x8f)
    (cmp_m8_imm8_effect_exact_data 0x100003121 (.base 2 .none) (by decide) (by decide) (by decide) 0x8f)
    ⟨h.rip,read⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (memLoad s.external (gpr s 2 + 0) 8) 0x8f := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_6,f,Refine.cmpSpec_CF,cmpSpec_ZF,Refine.toNat_lt_or_beq]
    rfl

theorem at3124 [DataModel σ] (h : CertCursor code origin s 0x3124) :
    ∃ t, CertCursor code origin t (if cond s 6 then 0x313e else 0x3126) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 6 then 0x313e else 0x3126)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100003124)
      (jcc_rel8_effect_step 0x100003124 6 0x18) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100003124)
      (jcc_rel8_effect_exact 0x100003124 6 0x18) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 6 then pcAt 0x313e else pcAt 0x3126) = _; cases cond s 6 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem at3126 [DataModel σ] [StackModel σ] (h : CertCursor code origin s 0x3126) :
    ∃ t, CertCursor code origin t 0x3fa9 ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h 0x3fa9
    (jmp_rel32_effect_step_data 0x100003126 0xe7e (Nat.lt_of_lt_of_le (by decide) h.wide))
    (jmp_rel32_effect_exact_data 0x100003126 0xe7e (Nat.lt_of_lt_of_le (by decide) h.wide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem at312b [DataModel σ] (h : CertCursor code origin s 0x312b)
    (read : DataReadable s (gpr s 2 + 0) 1) :
    ∃ t, CertCursor code origin t 0x312e ∧
      gpr t = gpr s ∧
      cond t 3 = !decide ((memLoad s.external (gpr s 2 + 0) 8).toNat < 0xa0) := by
  obtain ⟨t,go,e⟩ := certExec h 0x312e
    (cmp_m8_imm8_effect_step_data 0x10000312b (.base 2 .none) (by decide) (by decide) (by decide) 0xa0)
    (cmp_m8_imm8_effect_exact_data 0x10000312b (.base 2 .none) (by decide) (by decide) (by decide) 0xa0)
    ⟨h.rip,read⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (memLoad s.external (gpr s 2 + 0) 8) 0xa0 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_3,f,Refine.cmpSpec_CF]
    rfl

theorem at312e [DataModel σ] (h : CertCursor code origin s 0x312e) :
    ∃ t, CertCursor code origin t (if cond s 3 then 0x313e else 0x3130) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 3 then 0x313e else 0x3130)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000312e)
      (jcc_rel8_effect_step 0x10000312e 3 0xe) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000312e)
      (jcc_rel8_effect_exact 0x10000312e 3 0xe) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 3 then pcAt 0x313e else pcAt 0x3130) = _; cases cond s 3 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem at3130 [DataModel σ] [StackModel σ] (h : CertCursor code origin s 0x3130) :
    ∃ t, CertCursor code origin t 0x3fa9 ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h 0x3fa9
    (jmp_rel32_effect_step_data 0x100003130 0xe74 (Nat.lt_of_lt_of_le (by decide) h.wide))
    (jmp_rel32_effect_exact_data 0x100003130 0xe74 (Nat.lt_of_lt_of_le (by decide) h.wide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem at3135 [DataModel σ] (h : CertCursor code origin s 0x3135)
    (read : DataReadable s (gpr s 2 + 0) 1) :
    ∃ t, CertCursor code origin t 0x3138 ∧
      gpr t = gpr s ∧
      cond t 2 = decide ((memLoad s.external (gpr s 2 + 0) 8).toNat < 0x90) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3138
    (cmp_m8_imm8_effect_step_data 0x100003135 (.base 2 .none) (by decide) (by decide) (by decide) 0x90)
    (cmp_m8_imm8_effect_exact_data 0x100003135 (.base 2 .none) (by decide) (by decide) (by decide) 0x90)
    ⟨h.rip,read⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (memLoad s.external (gpr s 2 + 0) 8) 0x90 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_2,f,Refine.cmpSpec_CF]
    rfl

theorem at3138 [DataModel σ] (h : CertCursor code origin s 0x3138) :
    ∃ t, CertCursor code origin t (if cond s 2 then 0x3fa9 else 0x313e) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 2 then 0x3fa9 else 0x313e)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100003138)
      (jcc_rel32_effect_step 0x100003138 2 0xe6b) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100003138)
      (jcc_rel32_effect_exact 0x100003138 2 0xe6b) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 2 then pcAt 0x3fa9 else pcAt 0x313e) = _; cases cond s 2 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem at313e (h : CertCursor code origin s 0x313e) :
    ∃ t, CertCursor code origin t 0x3141 ∧
      gpr t = setReg (gpr s) 7 ((dword s 8).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3141
    (mov_r32_r32_rex_effect_step 0x10000313e 0x44 0xc7 (by decide) (by decide))
    (mov_r32_r32_rex_effect_exact 0x10000313e 0x44 0xc7 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem at3141 (h : CertCursor code origin s 0x3141) :
    ∃ t, CertCursor code origin t 0x3144 ∧
      gpr t = setReg (gpr s) 6 (gpr s 6 + gpr s 7) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3144
    (add_r64_r64_effect_step 0x100003141 0x48 0xfe (by decide) (by decide))
    (add_r64_r64_effect_exact 0x100003141 0x48 0xfe (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.flags,.rip]; simp; exact ne) rfl

theorem at3144 (h : CertCursor code origin s 0x3144) :
    ∃ t, CertCursor code origin t 0x3147 ∧
      gpr t = setReg (gpr s) 6 (gpr s 6 + 1) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3147
    (inc_r64_effect_step 0x100003144 0x48 0xc6 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x100003144 0x48 0xc6 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.flags,.rip]; simp; exact ne) rfl

theorem at3147 (h : CertCursor code origin s 0x3147) :
    ∃ t, CertCursor code origin t 0x314a ∧
      gpr t = setReg (gpr s) 8 ((dword s 8 ^^^ dword s 8).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x314a
    (xor_r32_r32_rex_effect_step 0x100003147 0x45 0xc0 (by decide) (by decide))
    (xor_r32_r32_rex_effect_exact 0x100003147 0x45 0xc0 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 8) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 8,.flags,.rip]; simp; exact ne) rfl

theorem at314a [DataModel σ] (h : CertCursor code origin s 0x314a)
    (read : DataReadable s (gpr s 2 + (gpr s 8 <<< (0 : Nat)) + 0) 1) :
    ∃ t, CertCursor code origin t 0x314e ∧
      gpr t = setReg (gpr s) 9 (mergeGPR 8 (memLoad s.external (gpr s 2 + (gpr s 8 <<< (0 : Nat)) + 0) 8) (gpr s 9)) := by
  obtain ⟨t,go,e⟩ := certExec h 0x314e
    (mov_r8_m8_rex_effect_step_data 0x10000314a 0x46 (by decide) 1 (.sib 2 (some 8) 0 .none) (by decide) (by decide) (by decide))
    (mov_r8_m8_rex_effect_exact_data 0x10000314a 0x46 (by decide) 1 (.sib 2 (some 8) 0 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,read⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 9) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 9,.rip]; simp; exact ne) rfl

theorem at314e (h : CertCursor code origin s 0x314e) :
    ∃ t, CertCursor code origin t 0x3152 ∧
      gpr t = setReg (gpr s) 9 (mergeGPR 8 (octet s 9 &&& 0xc0) (gpr s 9)) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3152
    (and_r8_imm8_rex_effect_step 0x10000314e 0x41 0xe1 0xc0 (by decide) (by decide) (by decide))
    (and_r8_imm8_rex_effect_exact 0x10000314e 0x41 0xe1 0xc0 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 9) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 9,.flags,.rip]; simp; exact ne) rfl

theorem at3152 (h : CertCursor code origin s 0x3152) :
    ∃ t, CertCursor code origin t 0x3156 ∧
      gpr t = gpr s ∧
      cond t 5 = !((octet s 9) == 0x80) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3156
    (cmp_r8_imm8_rex_effect_step 0x100003152 0x41 0xf9 0x80 (by decide) (by decide) (by decide))
    (cmp_r8_imm8_rex_effect_exact 0x100003152 0x41 0xf9 0x80 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (octet s 9) 0x80 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

theorem at3156 [DataModel σ] (h : CertCursor code origin s 0x3156) :
    ∃ t, CertCursor code origin t (if cond s 5 then 0x3fa9 else 0x315c) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 5 then 0x3fa9 else 0x315c)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100003156)
      (jcc_rel32_effect_step 0x100003156 5 0xe4d) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100003156)
      (jcc_rel32_effect_exact 0x100003156 5 0xe4d) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0x3fa9 else pcAt 0x315c) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem at315c (h : CertCursor code origin s 0x315c) :
    ∃ t, CertCursor code origin t 0x315f ∧
      gpr t = setReg (gpr s) 8 (gpr s 8 + 1) := by
  obtain ⟨t,go,e⟩ := certExec h 0x315f
    (inc_r64_effect_step 0x10000315c 0x49 0xc0 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x10000315c 0x49 0xc0 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 8) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 8,.flags,.rip]; simp; exact ne) rfl

theorem at315f (h : CertCursor code origin s 0x315f) :
    ∃ t, CertCursor code origin t 0x3162 ∧
      gpr t = gpr s ∧
      cond t 5 = !(dword s 7 == dword s 8) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3162
    (cmp_r32_r32_rex_effect_step 0x10000315f 0x44 0xc7 (by decide) (by decide))
    (cmp_r32_r32_rex_effect_exact 0x10000315f 0x44 0xc7 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 7) (dword s 8) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

theorem at3162 [DataModel σ] (h : CertCursor code origin s 0x3162) :
    ∃ t, CertCursor code origin t (if cond s 5 then 0x314a else 0x3164) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 5 then 0x314a else 0x3164)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100003162)
      (jcc_rel8_effect_step 0x100003162 5 0xe6) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100003162)
      (jcc_rel8_effect_exact 0x100003162 5 0xe6) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0x314a else pcAt 0x3164) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem at3164 (h : CertCursor code origin s 0x3164) :
    ∃ t, CertCursor code origin t 0x3167 ∧
      gpr t = setReg (gpr s) 2 (gpr s 6) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3167
    (mov_r64_r64_effect_step 0x100003164 0x48 0xf2 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100003164 0x48 0xf2 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem at3167 (h : CertCursor code origin s 0x3167) :
    ∃ t, CertCursor code origin t 0x316a ∧
      gpr t = setReg (gpr s) 6 (gpr s 2) := by
  obtain ⟨t,go,e⟩ := certExec h 0x316a
    (mov_r64_r64_effect_step 0x100003167 0x48 0xd6 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100003167 0x48 0xd6 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem at316a (h : CertCursor code origin s 0x316a) :
    ∃ t, CertCursor code origin t 0x316d ∧
      gpr t = gpr s ∧
      cond t 5 = !(dword s 10 == 0) := by
  obtain ⟨t,go,e⟩ := certExec h 0x316d
    (test_r32_r32_rex_effect_step 0x10000316a 0x45 0xd2 (by decide) (by decide))
    (test_r32_r32_rex_effect_exact 0x10000316a 0x45 0xd2 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have z : (CoreTransfer.status t).ZF = ((dword s 10 &&& dword s 10) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_5,z,BitVec.and_self]

theorem at316d [DataModel σ] (h : CertCursor code origin s 0x316d) :
    ∃ t, CertCursor code origin t (if cond s 5 then 0x30a7 else 0x3173) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 5 then 0x30a7 else 0x3173)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000316d)
      (jcc_rel32_effect_step 0x10000316d 5 0xffffff34) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000316d)
      (jcc_rel32_effect_exact 0x10000316d 5 0xffffff34) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0x30a7 else pcAt 0x3173) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked.Validation
