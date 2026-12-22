import Harness.Proofs.ProcessService.HighQuoteSpec
import Harness.Proofs.HighResponseFrame

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

namespace JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked.Hex
open Transport
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open _root_.JobChannel.Harness _root_.JobChannel.Harness.Tools
open ToolsArgs (digitValue hex4 hexLoop HexResult packDigit leChecks widenByte hex4_eq hex4_short)

variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u origin : X86.State σ}

private theorem x4386 [DataModel σ] (h : CertCursor hexCode origin s 0x4386) (rd : DataReadable s (gpr s 7 + 8) 8) :
    ∃ t, CertCursor hexCode origin t 0x438a ∧
      gpr t = setReg (gpr s) 1 (memLoad s.external (gpr s 7 + 8) 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x438a
    (mov_r64_m64_effect_step_data 0x100004386 0x48 (by decide) 1 (.base 7 (.d8 8)) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x100004386 0x48 (by decide) 1 (.base 7 (.d8 8)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

private theorem x438a [DataModel σ] (h : CertCursor hexCode origin s 0x438a) (rd : DataReadable s (gpr s 7 + 16) 8) :
    ∃ t, CertCursor hexCode origin t 0x438e ∧
      gpr t = setReg (gpr s) 2 (memLoad s.external (gpr s 7 + 16) 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x438e
    (mov_r64_m64_effect_step_data 0x10000438a 0x48 (by decide) 2 (.base 7 (.d8 16)) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x10000438a 0x48 (by decide) 2 (.base 7 (.d8 16)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

private theorem x438e (h : CertCursor hexCode origin s 0x438e) :
    ∃ t, CertCursor hexCode origin t 0x4391 ∧
      gpr t = setReg (gpr s) 2 (gpr s 2 - gpr s 1) := by
  obtain ⟨t,go,e⟩ := certExec h 0x4391
    (sub_r64_r64_effect_step 0x10000438e 0x48 0xca (by decide) (by decide))
    (sub_r64_r64_effect_exact 0x10000438e 0x48 0xca (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.flags,.rip]; simp; exact ne) rfl

private theorem x4391 (h : CertCursor hexCode origin s 0x4391) :
    ∃ t, CertCursor hexCode origin t 0x4393 ∧
      gpr t = setReg (gpr s) 0 ((dword s 0 ^^^ dword s 0).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x4393
    (xor_r32_r32_effect_step 0x100004391 0xc0 (by decide))
    (xor_r32_r32_effect_exact 0x100004391 0xc0 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

private theorem x4393 (h : CertCursor hexCode origin s 0x4393) :
    ∃ t, CertCursor hexCode origin t 0x4397 ∧
      gpr t = gpr s ∧
      cond t 12 = (decide ((gpr s 2).toInt < (4 : BitVec 64).toInt)) := by
  obtain ⟨t,go,e⟩ := certExec h 0x4397
    (cmp_r64_imm8_effect_step 0x100004393 0x48 0xfa 0x4 (by decide) (by decide) (by decide))
    (cmp_r64_imm8_effect_exact 0x100004393 0x48 0xfa 0x4 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (gpr s 2) 4 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_12,f,Refine.cmpSpec_lt]

private theorem x4397 [DataModel σ] (h : CertCursor hexCode origin s 0x4397) :
    ∃ t, CertCursor hexCode origin t (if cond s 12 then 0x43fa else 0x4399) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 12 then 0x43fa else 0x4399)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100004397) (jcc_rel8_effect_step 0x100004397 12 0x61) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100004397) (jcc_rel8_effect_exact 0x100004397 12 0x61) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 12 then pcAt 0x43fa else pcAt 0x4399) = _; cases cond s 12 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem x439a (h : CertCursor hexCode origin s 0x439a) :
    ∃ t, CertCursor hexCode origin t 0x439d ∧
      gpr t = setReg (gpr s) 5 (gpr s 4) := by
  obtain ⟨t,go,e⟩ := certExec h 0x439d
    (mov_r64_r64_effect_step 0x10000439a 0x48 0xe5 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x10000439a 0x48 0xe5 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 5) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 5,.rip]; simp; exact ne) rfl

private theorem x439d (h : CertCursor hexCode origin s 0x439d) :
    ∃ t, CertCursor hexCode origin t 0x43a0 ∧
      gpr t = setReg (gpr s) 1 (gpr s 1 + 1) := by
  obtain ⟨t,go,e⟩ := certExec h 0x43a0
    (inc_r64_effect_step 0x10000439d 0x48 0xc1 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x10000439d 0x48 0xc1 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl

private theorem x43a0 (h : CertCursor hexCode origin s 0x43a0) :
    ∃ t, CertCursor hexCode origin t 0x43a2 ∧
      gpr t = setReg (gpr s) 0 ((dword s 0 ^^^ dword s 0).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x43a2
    (xor_r32_r32_effect_step 0x1000043a0 0xc0 (by decide))
    (xor_r32_r32_effect_exact 0x1000043a0 0xc0 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

private theorem x43a2 (h : CertCursor hexCode origin s 0x43a2) :
    ∃ t, CertCursor hexCode origin t 0x43a7 ∧
      gpr t = setReg (gpr s) 2 (4) := by
  obtain ⟨t,go,e⟩ := certExec h 0x43a7
    (mov_r32_imm32_effect_step 0x1000043a2 0xba (by decide) 0x4)
    (mov_r32_imm32_effect_exact 0x1000043a2 0xba (by decide) 0x4)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

private theorem x43a7 [DataModel σ] (h : Binary.Site hexCode s 0x43a7)
    (w : DataWritable s (gpr s 7 + 8) 8) :
    ∃ t, Checked.PutBlock s t 0x43ab (gpr s 7 + 8) (gpr s 1) := by
  refine Checked.putBlock (n := 64) h 0x43ab w (gpr s 1)
    (mov_m64_r64_effect_step_data 0x1000043a7 0x48 (by decide) 1 (.base 7 (.d8 8)) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x1000043a7 0x48 (by decide) 1 (.base 7 (.d8 8)) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM64R64Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM64R64Effect]) rfl)

private theorem x43ab [DataModel σ] (h : CertCursor hexCode origin s 0x43ab) (rd : DataReadable s (gpr s 1 + (-1#64)) 1) :
    ∃ t, CertCursor hexCode origin t 0x43b0 ∧
      gpr t = setReg (gpr s) 8 ((memLoad s.external (gpr s 1 + (-1#64)) 8).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x43b0
    (movzx_r32_m8_rex_effect_step_data 0x1000043ab 0x44 (by decide) 0 (.base 1 (.d8 0xff)) (by decide) (by decide) (by decide))
    (movzx_r32_m8_rex_effect_exact_data 0x1000043ab 0x44 (by decide) 0 (.base 1 (.d8 0xff)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 8) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 8,.rip]; simp; exact ne) rfl

private theorem x43b0 (h : CertCursor hexCode origin s 0x43b0) :
    ∃ t, CertCursor hexCode origin t 0x43b3 ∧
      gpr t = setReg (gpr s) 0 ((dword s 0 <<< 4).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x43b3
    (shl_r32_imm8_effect_step 0x1000043b0 0xe0 0x4 (by decide) (by decide))
    (shl_r32_imm8_effect_exact 0x1000043b0 0xe0 0x4 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

private theorem x43b3 (h : CertCursor hexCode origin s 0x43b3) :
    ∃ t, CertCursor hexCode origin t 0x43b7 ∧
      gpr t = setReg (gpr s) 9 (((gpr s 8 + (-48#64)).setWidth 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x43b7
    (lea_r32_rex_effect_step 0x1000043b3 0x45 (by decide) 1 (.base 8 (.d8 0xd0)) (by decide) (by decide) (by decide))
    (lea_r32_rex_effect_exact 0x1000043b3 0x45 (by decide) 1 (.base 8 (.d8 0xd0)) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 9) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 9,.rip]; simp; exact ne) rfl

private theorem x43b7 (h : CertCursor hexCode origin s 0x43b7) :
    ∃ t, CertCursor hexCode origin t 0x43bb ∧
      gpr t = gpr s ∧
      cond t 7 = !decide ((octet s 9).toNat ≤ 9) := by
  obtain ⟨t,go,e⟩ := certExec h 0x43bb
    (cmp_r8_imm8_rex_effect_step 0x1000043b7 0x41 0xf9 0x9 (by decide) (by decide) (by decide))
    (cmp_r8_imm8_rex_effect_exact 0x1000043b7 0x41 0xf9 0x9 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (octet s 9) 9 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_7,f,Refine.cmpSpec_CF,cmpSpec_ZF,Refine.toNat_lt_or_beq]
    rfl

private theorem x43bb [DataModel σ] (h : CertCursor hexCode origin s 0x43bb) :
    ∃ t, CertCursor hexCode origin t (if cond s 7 then 0x43c5 else 0x43bd) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 7 then 0x43c5 else 0x43bd)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000043bb) (jcc_rel8_effect_step 0x1000043bb 7 0x8) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000043bb) (jcc_rel8_effect_exact 0x1000043bb 7 0x8) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 7 then pcAt 0x43c5 else pcAt 0x43bd) = _; cases cond s 7 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem x43bd (h : CertCursor hexCode origin s 0x43bd) :
    ∃ t, CertCursor hexCode origin t 0x43c0 ∧
      gpr t = setReg (gpr s) 0 ((dword s 0 + dword s 8).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x43c0
    (add_r32_r32_rex_effect_step 0x1000043bd 0x44 0xc0 (by decide) (by decide))
    (add_r32_r32_rex_effect_exact 0x1000043bd 0x44 0xc0 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

private theorem x43c0 (h : CertCursor hexCode origin s 0x43c0) :
    ∃ t, CertCursor hexCode origin t 0x43c3 ∧
      gpr t = setReg (gpr s) 0 ((dword s 0 + (-48#32)).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x43c3
    (add_r32_imm8_effect_step 0x1000043c0 0xc0 0xd0 (by decide) (by decide))
    (add_r32_imm8_effect_exact 0x1000043c0 0xc0 0xd0 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

private theorem x43c3 [DataModel σ] [StackModel σ] (h : CertCursor hexCode origin s 0x43c3) :
    ∃ t, CertCursor hexCode origin t 0x43e7 ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h 0x43e7
    (jmp_rel8_effect_step_data 0x1000043c3 0x22 (Nat.lt_of_lt_of_le (by decide) h.wide))
    (jmp_rel8_effect_exact_data 0x1000043c3 0x22 (Nat.lt_of_lt_of_le (by decide) h.wide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem x43c5 (h : CertCursor hexCode origin s 0x43c5) :
    ∃ t, CertCursor hexCode origin t 0x43c9 ∧
      gpr t = setReg (gpr s) 9 (((gpr s 8 + (-97#64)).setWidth 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x43c9
    (lea_r32_rex_effect_step 0x1000043c5 0x45 (by decide) 1 (.base 8 (.d8 0x9f)) (by decide) (by decide) (by decide))
    (lea_r32_rex_effect_exact 0x1000043c5 0x45 (by decide) 1 (.base 8 (.d8 0x9f)) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 9) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 9,.rip]; simp; exact ne) rfl

private theorem x43c9 (h : CertCursor hexCode origin s 0x43c9) :
    ∃ t, CertCursor hexCode origin t 0x43cd ∧
      gpr t = gpr s ∧
      cond t 7 = !decide ((octet s 9).toNat ≤ 5) := by
  obtain ⟨t,go,e⟩ := certExec h 0x43cd
    (cmp_r8_imm8_rex_effect_step 0x1000043c9 0x41 0xf9 0x5 (by decide) (by decide) (by decide))
    (cmp_r8_imm8_rex_effect_exact 0x1000043c9 0x41 0xf9 0x5 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (octet s 9) 5 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_7,f,Refine.cmpSpec_CF,cmpSpec_ZF,Refine.toNat_lt_or_beq]
    rfl

private theorem x43cd [DataModel σ] (h : CertCursor hexCode origin s 0x43cd) :
    ∃ t, CertCursor hexCode origin t (if cond s 7 then 0x43d7 else 0x43cf) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 7 then 0x43d7 else 0x43cf)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000043cd) (jcc_rel8_effect_step 0x1000043cd 7 0x8) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000043cd) (jcc_rel8_effect_exact 0x1000043cd 7 0x8) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 7 then pcAt 0x43d7 else pcAt 0x43cf) = _; cases cond s 7 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem x43cf (h : CertCursor hexCode origin s 0x43cf) :
    ∃ t, CertCursor hexCode origin t 0x43d2 ∧
      gpr t = setReg (gpr s) 0 ((dword s 0 + dword s 8).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x43d2
    (add_r32_r32_rex_effect_step 0x1000043cf 0x44 0xc0 (by decide) (by decide))
    (add_r32_r32_rex_effect_exact 0x1000043cf 0x44 0xc0 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

private theorem x43d2 (h : CertCursor hexCode origin s 0x43d2) :
    ∃ t, CertCursor hexCode origin t 0x43d5 ∧
      gpr t = setReg (gpr s) 0 ((dword s 0 + (-87#32)).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x43d5
    (add_r32_imm8_effect_step 0x1000043d2 0xc0 0xa9 (by decide) (by decide))
    (add_r32_imm8_effect_exact 0x1000043d2 0xc0 0xa9 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

private theorem x43d5 [DataModel σ] [StackModel σ] (h : CertCursor hexCode origin s 0x43d5) :
    ∃ t, CertCursor hexCode origin t 0x43e7 ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h 0x43e7
    (jmp_rel8_effect_step_data 0x1000043d5 0x10 (Nat.lt_of_lt_of_le (by decide) h.wide))
    (jmp_rel8_effect_exact_data 0x1000043d5 0x10 (Nat.lt_of_lt_of_le (by decide) h.wide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem x43d7 (h : CertCursor hexCode origin s 0x43d7) :
    ∃ t, CertCursor hexCode origin t 0x43db ∧
      gpr t = setReg (gpr s) 9 (((gpr s 8 + (-65#64)).setWidth 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x43db
    (lea_r32_rex_effect_step 0x1000043d7 0x45 (by decide) 1 (.base 8 (.d8 0xbf)) (by decide) (by decide) (by decide))
    (lea_r32_rex_effect_exact 0x1000043d7 0x45 (by decide) 1 (.base 8 (.d8 0xbf)) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 9) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 9,.rip]; simp; exact ne) rfl

private theorem x43db (h : CertCursor hexCode origin s 0x43db) :
    ∃ t, CertCursor hexCode origin t 0x43df ∧
      gpr t = gpr s ∧
      cond t 7 = !decide ((octet s 9).toNat ≤ 5) := by
  obtain ⟨t,go,e⟩ := certExec h 0x43df
    (cmp_r8_imm8_rex_effect_step 0x1000043db 0x41 0xf9 0x5 (by decide) (by decide) (by decide))
    (cmp_r8_imm8_rex_effect_exact 0x1000043db 0x41 0xf9 0x5 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (octet s 9) 5 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_7,f,Refine.cmpSpec_CF,cmpSpec_ZF,Refine.toNat_lt_or_beq]
    rfl

private theorem x43df [DataModel σ] (h : CertCursor hexCode origin s 0x43df) :
    ∃ t, CertCursor hexCode origin t (if cond s 7 then 0x43f7 else 0x43e1) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 7 then 0x43f7 else 0x43e1)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000043df) (jcc_rel8_effect_step 0x1000043df 7 0x16) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000043df) (jcc_rel8_effect_exact 0x1000043df 7 0x16) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 7 then pcAt 0x43f7 else pcAt 0x43e1) = _; cases cond s 7 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem x43e1 (h : CertCursor hexCode origin s 0x43e1) :
    ∃ t, CertCursor hexCode origin t 0x43e4 ∧
      gpr t = setReg (gpr s) 0 ((dword s 0 + dword s 8).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x43e4
    (add_r32_r32_rex_effect_step 0x1000043e1 0x44 0xc0 (by decide) (by decide))
    (add_r32_r32_rex_effect_exact 0x1000043e1 0x44 0xc0 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

private theorem x43e4 (h : CertCursor hexCode origin s 0x43e4) :
    ∃ t, CertCursor hexCode origin t 0x43e7 ∧
      gpr t = setReg (gpr s) 0 ((dword s 0 + (-55#32)).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x43e7
    (add_r32_imm8_effect_step 0x1000043e4 0xc0 0xc9 (by decide) (by decide))
    (add_r32_imm8_effect_exact 0x1000043e4 0xc0 0xc9 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

private theorem x43e7 (h : CertCursor hexCode origin s 0x43e7) :
    ∃ t, CertCursor hexCode origin t 0x43ea ∧
      gpr t = setReg (gpr s) 1 (gpr s 1 + 1) := by
  obtain ⟨t,go,e⟩ := certExec h 0x43ea
    (inc_r64_effect_step 0x1000043e7 0x48 0xc1 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x1000043e7 0x48 0xc1 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl

private theorem x43ea (h : CertCursor hexCode origin s 0x43ea) :
    ∃ t, CertCursor hexCode origin t 0x43ec ∧
      gpr t = setReg (gpr s) 2 ((dword s 2 - 1).setWidth 64) ∧
      cond t 5 = !((dword s 2 - 1) == 0) := by
  obtain ⟨t,go,e⟩ := certExec h 0x43ec
    (dec_r32_effect_step 0x1000043ea 0xca (by decide) (by decide))
    (dec_r32_effect_exact 0x1000043ea 0xca (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · refine written (t := t) (s := s) (d := 2) e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.flags,.rip]; simp; exact ne) rfl
  · have f : (CoreTransfer.status t).ZF = ((dword s 2 - 1) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_5,f]

private theorem x43ec [DataModel σ] (h : CertCursor hexCode origin s 0x43ec) :
    ∃ t, CertCursor hexCode origin t (if cond s 5 then 0x43a7 else 0x43ee) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 5 then 0x43a7 else 0x43ee)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000043ec) (jcc_rel8_effect_step 0x1000043ec 5 0xb9) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000043ec) (jcc_rel8_effect_exact 0x1000043ec 5 0xb9) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0x43a7 else pcAt 0x43ee) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem x43ee [DataModel σ] (h : Binary.Site hexCode s 0x43ee)
    (w : DataWritable s (gpr s 6 + 0) 4) :
    ∃ t, Checked.PutBlock s t 0x43f0 (gpr s 6 + 0) (dword s 0) := by
  refine Checked.putBlock (n := 32) h 0x43f0 w (dword s 0)
    (mov_m32_r32_low_effect_step_data 0x1000043ee 0 (.base 6 .none) (by decide) (by decide) (by decide))
    (mov_m32_r32_low_effect_exact_data 0x1000043ee 0 (.base 6 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM32R32LowEffect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM32R32LowEffect]) rfl)

private theorem x43f0 (h : CertCursor hexCode origin s 0x43f0) :
    ∃ t, CertCursor hexCode origin t 0x43f5 ∧
      gpr t = setReg (gpr s) 0 (1) := by
  obtain ⟨t,go,e⟩ := certExec h 0x43f5
    (mov_r32_imm32_effect_step 0x1000043f0 0xb8 (by decide) 0x1)
    (mov_r32_imm32_effect_exact 0x1000043f0 0xb8 (by decide) 0x1)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

private theorem x43f5 [DataModel σ] [StackModel σ] (h : CertCursor hexCode origin s 0x43f5) :
    ∃ t, CertCursor hexCode origin t 0x43f9 ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h 0x43f9
    (jmp_rel8_effect_step_data 0x1000043f5 0x2 (Nat.lt_of_lt_of_le (by decide) h.wide))
    (jmp_rel8_effect_exact_data 0x1000043f5 0x2 (Nat.lt_of_lt_of_le (by decide) h.wide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem x43f7 (h : CertCursor hexCode origin s 0x43f7) :
    ∃ t, CertCursor hexCode origin t 0x43f9 ∧
      gpr t = setReg (gpr s) 0 ((dword s 0 ^^^ dword s 0).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x43f9
    (xor_r32_r32_effect_step 0x1000043f7 0xc0 (by decide))
    (xor_r32_r32_effect_exact 0x1000043f7 0xc0 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

variable [DataModel σ] [StackModel σ]

private theorem classifyDigit {v : Nat} {b : UInt8} (h : CertCursor hexCode origin s 0x43b3)
    (byte : gpr s 8 = b.toBitVec.setWidth 64)
    (shifted : dword s 0 = BitVec.ofNat 32 v <<< 4) :
    ∃ t, CertCursor hexCode origin t (if (digitValue b).isSome then 0x43e7 else 0x43f7) ∧
      (∀ j, j ≠ 0 → j ≠ 9 → gpr t j = gpr s j) ∧
      (∀ d, digitValue b = some d → gpr t 0 = (BitVec.ofNat 32 (16*v+d)).setWidth 64) := by
  obtain ⟨c1,c2,c3,l1,l2,l3⟩ := leChecks b
  obtain ⟨a,pa,ga⟩ := x43b3 h
  obtain ⟨c,pc,gc,fc⟩ := x43b7 pa
  obtain ⟨e,pe,ge⟩ := x43bb pc
  have f1 : cond c 7 = !decide (b - 48 ≤ 9) := by
    rw [fc,octet,ga,byte]; exact c1
  rw [f1] at pe
  unfold ToolsArgs.digitValue
  by_cases one : b - 48 ≤ 9
  · rw [ite_eq_left one]
    rw [decide_eq_true one] at pe
    obtain ⟨i,pi,gi⟩ := x43bd pe
    obtain ⟨j,pj,gj⟩ := x43c0 pi
    obtain ⟨t,pt,gt⟩ := x43c3 pj
    refine ⟨t,pt,?_,?_⟩
    · intro r r1 r10
      rw [gt,gj,gi,ge,gc,ga]
      simp only [setReg,ite_eq_right r1,ite_eq_right r10]
    · intro d eq
      cases eq
      have low : dword e 0 = BitVec.ofNat 32 v <<< 4 := by rw [dword,ge,gc,ga]; exact shifted
      have dig : dword e 8 = BitVec.ofNat 32 b.toNat := by
        rw [dword,ge,gc,ga]; change (gpr s 8).setWidth 32 = _; rw [byte,widenByte]
      rw [gt,gj,dword,gi,low,dig]
      exact packDigit v b 48 (l1 one)
  rw [ite_eq_right one]
  rw [decide_eq_false one] at pe
  obtain ⟨f,pf,gf⟩ := x43c5 pe
  obtain ⟨g,pg,gg,fg⟩ := x43c9 pf
  obtain ⟨k,pk,gk⟩ := x43cd pg
  have f2 : cond g 7 = !decide (b - 97 ≤ 5) := by
    rw [fg,octet,gf,ge,gc,ga]
    change (!decide (((((gpr s 8 + (-97#64)).setWidth 32).setWidth 64).setWidth 8).toNat ≤ 5)) = _
    rw [byte]; exact c2
  rw [f2] at pk
  by_cases two : b - 97 ≤ 5
  · rw [ite_eq_left two]
    rw [decide_eq_true two] at pk
    obtain ⟨i,pi,gi⟩ := x43cf pk
    obtain ⟨j,pj,gj⟩ := x43d2 pi
    obtain ⟨t,pt,gt⟩ := x43d5 pj
    refine ⟨t,pt,?_,?_⟩
    · intro r r1 r10
      rw [gt,gj,gi,gk,gg,gf,ge,gc,ga]
      simp only [setReg,ite_eq_right r1,ite_eq_right r10]
    · intro d eq
      cases eq
      have low : dword k 0 = BitVec.ofNat 32 v <<< 4 := by rw [dword,gk,gg,gf,ge,gc,ga]; exact shifted
      have dig : dword k 8 = BitVec.ofNat 32 b.toNat := by
        rw [dword,gk,gg,gf,ge,gc,ga]; change (gpr s 8).setWidth 32 = _; rw [byte,widenByte]
      rw [gt,gj,dword,gi,low,dig]
      exact packDigit v b 87 (l2 two)
  rw [ite_eq_right two]
  rw [decide_eq_false two] at pk
  obtain ⟨l,pl,gl⟩ := x43d7 pk
  obtain ⟨m,pm,gm,fm⟩ := x43db pl
  obtain ⟨n,pn,gn⟩ := x43df pm
  have f3 : cond m 7 = !decide (b - 65 ≤ 5) := by
    rw [fm,octet,gl,gk,gg,gf,ge,gc,ga]
    change (!decide (((((gpr s 8 + (-65#64)).setWidth 32).setWidth 64).setWidth 8).toNat ≤ 5)) = _
    rw [byte]; exact c3
  rw [f3] at pn
  by_cases three : b - 65 ≤ 5
  · rw [ite_eq_left three]
    rw [decide_eq_true three] at pn
    obtain ⟨i,pi,gi⟩ := x43e1 pn
    obtain ⟨t,pt,gt⟩ := x43e4 pi
    refine ⟨t,pt,?_,?_⟩
    · intro r r1 r10
      rw [gt,gi,gn,gm,gl,gk,gg,gf,ge,gc,ga]
      simp only [setReg,ite_eq_right r1,ite_eq_right r10]
    · intro d eq
      cases eq
      have low : dword n 0 = BitVec.ofNat 32 v <<< 4 := by
        rw [dword,gn,gm,gl,gk,gg,gf,ge,gc,ga]; exact shifted
      have dig : dword n 8 = BitVec.ofNat 32 b.toNat := by
        rw [dword,gn,gm,gl,gk,gg,gf,ge,gc,ga]
        change (gpr s 8).setWidth 32 = _
        rw [byte,widenByte]
      rw [gt,dword,gi,low,dig]
      exact packDigit v b 55 (l3 three)
  · rw [ite_eq_right three]
    rw [decide_eq_false three] at pn
    refine ⟨n,pn,?_,by intro d eq; cases eq⟩
    intro r _ r10
    rw [gn,gm,gl,gk,gg,gf,ge,gc,ga]
    simp only [setReg,ite_eq_right r10]

private def Unchanged (s t : X86.State σ) : Prop :=
  ∀ j, j ≠ 0 → j ≠ 1 → j ≠ 2 → j ≠ 8 → j ≠ 9 → j ≠ 10 → gpr t j = gpr s j

omit [Bindings] translation events in
private theorem input_next (s : X86.State σ) (k : Nat) :
    inputPtr s (k+1) = inputPtr s k + 1 := by
  rw [inputPtr,inputPtr,BitVec.ofNat_add,← BitVec.add_assoc]
  rfl

private def fixedRegs : List Reg := [3,6,7,12,13,14,15]

private structure AtHex (s t : X86.State σ) (pc k : Nat) : Prop extends Binary.Site hexCode t pc where
  path : LocalPath hexCode s t
  cert : CertWalk s t
  mem : t.external = afterDigits s k
  sp : stackPtr t = pushAddr s
  fixed : ∀ j ∈ fixedRegs, gpr t j = gpr s j

private structure Iterating (s t : X86.State σ) (k v : Nat) : Prop extends AtHex s t 0x43a7 k where
  address : gpr t 1 = inputPtr s (k+1)
  accum : dword t 0 = BitVec.ofNat 32 v
  count : dword t 2 = BitVec.ofNat 32 (4-k)

private structure Finished (s t : X86.State σ) (k : Nat) (res : Option Nat) : Prop
    extends AtHex s t (if res.isSome then 0x43ee else 0x43f7) k where
  le : k ≤ 4
  value : ∀ v, res = some v → k = 4 ∧ dword t 0 = BitVec.ofNat 32 v

omit [StackModel σ] [DataModel σ] in
private theorem AtHex.later {i j k : Nat} (h : AtHex s t i k) (p : CertCursor hexCode t u j)
    (same : Unchanged t u) : AtHex s u j k := by
  refine ⟨p.toSite,h.path.join p.route,h.cert.join p.cert,p.mem.trans h.mem,?_,?_⟩
  · exact (same 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.sp
  · intro r hr
    have good : ∀ x ∈ fixedRegs, x ≠ 0 ∧ x ≠ 1 ∧ x ≠ 2 ∧ x ≠ 8 ∧ x ≠ 9 ∧ x ≠ 10 := by decide
    obtain ⟨a,b,c,d,e,f⟩ := good r hr
    exact (same r a b c d e f).trans (h.fixed r hr)

omit [Bindings] translation events [MemoryModel σ] [StackModel σ] [DataModel σ] in
private theorem unchg_trans {a b c : X86.State σ} (h : Unchanged a b) (g : Unchanged b c) :
    Unchanged a c := fun j x y z u v w => (g j x y z u v w).trans (h j x y z u v w)

omit [Bindings] in
private theorem countdown : ∀ k : Fin 4,
    let x := BitVec.ofNat 32 (4-k.val) - 1
    (!(x == 0)) = !decide (k.val = 3) ∧
      (x.setWidth 64).setWidth 32 = BitVec.ofNat 32 (4-(k.val+1)) := by decide

private theorem hexIteration {raw : Bytes} {k v : Nat} {b : UInt8}
    (layout : HexLayout s raw) (h : Iterating s t k v) (small : k < 4) (byte : raw[k]? = some b) :
    ∃ u, match digitValue b with
      | none => Finished s u (k+1) none
      | some d => if k = 3 then Finished s u (k+1) (some (16*v+d))
                  else Iterating s u (k+1) (16*v+d) := by
  have ptr := h.fixed 7 (by decide)
  have wr : DataWritable t (gpr t 7 + 8) 8 := by
    rw [ptr]
    exact layout.cursor k small t h.mem
  obtain ⟨a,w⟩ := x43a7 h.toSite wr
  have mem : a.external = afterDigits s (k+1) := by
    rw [w.mem,ptr,h.address,afterDigits]
    rw [h.mem]
  have a0 : AtHex s a 0x43ab (k+1) := by
    refine ⟨⟨w.ready,w.rip,h.wide,layout.code _ small a mem⟩,
      h.path.join (w.toPutBlock.path h.toSite.start),h.cert.join (.one w.cert),mem,?_,?_⟩
    · change gpr a 4 = _
      rw [w.regs]; exact h.sp
    · rw [w.regs]; exact h.fixed
  obtain ⟨rd,contents⟩ := layout.input k small b byte a mem
  have address : gpr a 1 + (-1#64) = inputPtr s k := by
    rw [w.regs,h.address,input_next,BitVec.add_neg_eq_sub]
    exact BitVec.add_sub_cancel _ _
  obtain ⟨c,pc,gc⟩ := x43ab (CertCursor.start a0.toSite) (address.symm ▸ rd)
  rw [address,contents] at gc
  obtain ⟨e,pe,ge⟩ := x43b0 pc
  have cur : dword c 0 = BitVec.ofNat 32 v := by rw [dword,gc,w.regs]; exact h.accum
  have shifted : dword e 0 = BitVec.ofNat 32 v <<< 4 := by
    rw [dword,ge,cur]
    change ((BitVec.ofNat 32 v <<< 4).setWidth 64).setWidth 32 = _
    rw [BitVec.setWidth_setWidth_of_le _ (by decide),BitVec.setWidth_eq]
  have x : gpr e 8 = b.toBitVec.setWidth 64 := by rw [ge,gc]; rfl
  obtain ⟨f,pf,kf,value⟩ := classifyDigit pe x shifted
  have preserve : Unchanged a f := by
    intro j h1 _ _ h9 h10 _
    rw [kf j h1 h10,ge,gc]
    simp only [setReg,ite_eq_right h1,ite_eq_right h9]

  cases dig : digitValue b with
  | none =>
    rw [dig] at pf
    exact ⟨f,a0.later pf preserve,small,by intro v eq; cases eq⟩
  | some d =>
    rw [dig] at pf
    obtain ⟨i,pi,gi⟩ := x43e7 pf
    obtain ⟨j,pj,gj,fj⟩ := x43ea pi
    obtain ⟨u,pu,gu⟩ := x43ec pj
    have count : dword i 2 = BitVec.ofNat 32 (4-k) := by
      rw [dword,gi]
      change (gpr f 2).setWidth 32 = _
      rw [kf 2 (by decide) (by decide),ge,gc,w.regs]; exact h.count
    have keep : Unchanged f u := by
      intro r _ h1 h2 _ _ _
      rw [gu,gj,gi]
      simp only [setReg,ite_eq_right h1,ite_eq_right h2]
    obtain ⟨back,num⟩ := countdown ⟨k,small⟩
    rw [fj,count,back] at pu
    have step := a0.later pu (unchg_trans preserve keep)
    have result : dword u 0 = BitVec.ofNat 32 (16*v+d) := by
      rw [dword,gu,gj,gi]
      change (gpr f 0).setWidth 32 = _
      rw [value d dig,BitVec.setWidth_setWidth_of_le _ (by decide),BitVec.setWidth_eq]
    refine ⟨u,?_⟩
    dsimp only
    by_cases last : k = 3
    · rw [ite_eq_left last]
      rw [decide_eq_true last] at step
      exact ⟨step,small,by intro v eq; cases eq; exact ⟨by omega,result⟩⟩
    · rw [ite_eq_right last]
      rw [decide_eq_false last] at step
      refine ⟨step,?_,result,?_⟩
      · rw [gu,gj,gi,kf 1 (by decide) (by decide),ge,gc,w.regs,input_next (k := k+1)]
        exact congrArg (· + 1) h.address
      · rw [dword,gu,gj,count]
        exact num

private theorem fourDigits {raw : Bytes} (layout : HexLayout s raw)
    (h : Iterating s t 0 0) (enough : 4 ≤ raw.length) :
    ∃ u, Finished s u (raw.length - (hex4 raw).rest.length) (hex4 raw).written := by
  rw [hex4,ite_eq_right (Nat.not_lt_of_ge enough)]
  match raw with
  | [] | [_] | [_,_] | [_,_,_] => contradiction
  | a :: b :: c :: d :: rest =>
    obtain ⟨u,hu⟩ := hexIteration layout h (by decide) (b := a) rfl
    cases e : digitValue a with
    | none =>
      rw [e] at hu
      simp only [hexLoop,e,List.length_cons]
      exact ⟨u,by rw [show rest.length+1+1+1+1-(rest.length+1+1+1) = 1 by omega]; exact hu⟩
    | some x =>
      rw [e] at hu
      obtain ⟨v,hv⟩ := hexIteration layout hu (by decide) (b := b) rfl
      cases f : digitValue b with
      | none =>
        rw [f] at hv
        simp only [hexLoop,e,f,List.length_cons]
        exact ⟨v,by rw [show rest.length+1+1+1+1-(rest.length+1+1) = 2 by omega]; exact hv⟩
      | some y =>
        rw [f] at hv
        obtain ⟨w,hw⟩ := hexIteration layout hv (by decide) (b := c) rfl
        cases g : digitValue c with
        | none =>
          rw [g] at hw
          simp only [hexLoop,e,f,g,List.length_cons]
          exact ⟨w,by rw [show rest.length+1+1+1+1-(rest.length+1) = 3 by omega]; exact hw⟩
        | some z =>
          rw [g] at hw
          obtain ⟨q,hq⟩ := hexIteration layout hw (by decide) (b := d) rfl
          cases j : digitValue d <;> rw [j] at hq <;>
            simp only [hexLoop,e,f,g,j,List.length_cons] <;>
            exact ⟨q,by rw [show rest.length+1+1+1+1-rest.length = 4 by omega]; exact hq⟩

private def Stable (s t : X86.State σ) :=
  ∀ r, r ≠ 0 → r ≠ 1 → r ≠ 2 → gpr t r = gpr s r

omit [StackModel σ] in
private theorem testLength {raw : Bytes} (layout : HexLayout s raw)
    (h : Binary.Site hexCode s 0x4386) :
    ∃ t, CertCursor hexCode s t (if raw.length < 4 then 0x43fa else 0x4399) ∧
      Stable s t ∧ gpr t 1 = startPtr s ∧ dword t 0 = 0 := by
  obtain ⟨a,pa,ga⟩ := x4386 (CertCursor.start h) layout.first
  obtain ⟨b,pb,gb⟩ := x438a pa (by rw [ga]; exact layout.last.of_external_eq pa.mem)
  obtain ⟨c,pc,gc⟩ := x438e pb
  obtain ⟨d,pd,gd⟩ := x4391 pc
  obtain ⟨e,pe,ge,fe⟩ := x4393 pd
  obtain ⟨t,pt,gt⟩ := x4397 pe
  rw [BitVec.xor_self] at gd
  have diff : (gpr d 2).toNat = raw.length := by
    rw [gd,gc,gb,ga,pa.mem]
    exact layout.size
  have pos : (gpr d 2).msb = false := by
    rw [BitVec.msb_eq_false_iff_two_mul_lt,diff]
    have := layout.bound
    omega
  simp only [fe,BitVec.toInt_eq_toNat_of_msb pos,diff,show (4 : BitVec 64).toInt = 4 by rfl,
      decide_eq_true_eq,show (↑raw.length : Int) < 4 ↔ raw.length < 4 by omega] at pt
  refine ⟨t,pt,?_,?_,?_⟩
  · intro r r0 r1 r2
    rw [gt,ge,gd,gc,gb,ga]
    simp only [setReg,ite_eq_right r0,ite_eq_right r1,ite_eq_right r2]
  · rw [gt,ge,gd,gc,gb,ga]; rfl
  · rw [dword,gt,ge,gd]; rfl

private theorem hexStart {raw : Bytes} (layout : HexLayout s raw)
    (h : CertCursor hexCode s u 0x4399) (stable : Stable s u) (cur : gpr u 1 = startPtr s) :
    ∃ t, Iterating s t 0 0 := by
  have push : pushAddr u = pushAddr s := by
    rw [pushAddr,pushAddr,show stackPtr u = stackPtr s from stable 4 (by decide) (by decide) (by decide)]
  obtain ⟨q,w⟩ := h.toSite.pushReg (by rw [push]; exact layout.spill.of_external_eq h.mem)
    0x439a 5 1 (push_r64_effect_step_data 0x100004399 0x55 (by decide))
    (push_r64_effect_exact_data 0x100004399 0x55 (by decide)) rfl rfl rfl
  have edge := certRecord h.toSite
    (push_r64_effect_step_data 0x100004399 0x55 (by decide))
    (push_r64_effect_exact_data 0x100004399 0x55 (by decide))
    ⟨h.rip,by rw [push]; exact layout.spill.of_external_eq h.mem⟩ rfl rfl
    w.step (by rw [w.rip]; decide)
  have mem : q.external = afterDigits s 0 := by
    rw [w.mem,push,h.mem,stable 5 (by decide) (by decide) (by decide),afterDigits]
  have enter : Binary.Site hexCode q 0x439a :=
    ⟨w.ready,w.rip,h.wide,layout.code 0 (by decide) q mem⟩
  obtain ⟨f,pf,gf⟩ := x439a (CertCursor.start enter)
  obtain ⟨i,pi,gi⟩ := x439d pf
  obtain ⟨j,pj,gj⟩ := x43a0 pi
  obtain ⟨t,pt,gt⟩ := x43a2 pj
  rw [BitVec.xor_self] at gj
  have path : LocalPath hexCode s t :=
    h.route.join (.cons (by rw [Member,h.rip]; decide) w.step pt.route)
  have stack : stackPtr t = pushAddr s := by
    change gpr t 4 = _
    rw [gt,gj,gi,gf]
    exact w.sp.trans push
  have fixed : ∀ r ∈ fixedRegs, gpr t r = gpr s r := by
    intro r hr
    obtain ⟨h0,h1,h2,h4,h5⟩ :=
      (show ∀ r ∈ fixedRegs, r ≠ 0 ∧ r ≠ 1 ∧ r ≠ 2 ∧ r ≠ 4 ∧ r ≠ 5 by decide) r hr
    rw [gt,gj,gi,gf]
    simp only [setReg,ite_eq_right h0,ite_eq_right h1,ite_eq_right h2,ite_eq_right h5]
    exact (w.keep r (by simpa using h4)).trans (stable r h0 h1 h2)
  refine ⟨t,⟨pt.toSite,path,h.cert.join (.cons edge pt.cert),pt.mem.trans mem,stack,fixed⟩,?_,?_,?_⟩
  · rw [gt,gj,gi,gf]
    change gpr q 1 + 1 = _
    rw [w.keep 1 (by decide),cur]
    rfl
  · rw [dword,gt,gj]; rfl
  · rw [dword,gt]; rfl

private structure HexPop (s t : X86.State σ) (k : Nat) (res : Option Nat) : Prop
    extends Binary.Site hexCode t 0x43f9 where
  path : LocalPath hexCode s t
  cert : CertWalk s t
  mem : t.external = hexStores s k res
  sp : stackPtr t = pushAddr s
  saved : ∀ j ∈ fixedRegs, gpr t j = gpr s j
  value : gpr t 0 = if res.isSome then 1 else 0

private theorem hexOutput {raw : Bytes} (layout : HexLayout s raw) {k : Nat} {res : Option Nat}
    (h : Finished s t k res) : ∃ u, HexPop s u k res := by
  cases res with
  | none =>
    obtain ⟨a,pa,ga⟩ := x43f7 (CertCursor.start h.toSite)
    rw [BitVec.xor_self] at ga
    refine ⟨a,pa.toSite,h.path.join pa.route,h.cert.join pa.cert,pa.mem.trans h.mem,?_,?_,?_⟩
    · change gpr a 4 = _
      rw [ga]; exact h.sp
    · intro j hj
      have h0 := (show ∀ j ∈ fixedRegs, j ≠ 0 by decide) j hj
      rw [ga,setReg,ite_eq_right h0,h.fixed j hj]
    · rw [ga]; rfl
  | some v =>
    obtain ⟨len,val⟩ := h.value v rfl
    subst k
    have buf : gpr t 6 + 0 = gpr s 6 := by
      rw [h.fixed 6 (by decide)]; exact BitVec.add_zero _
    have store : DataWritable t (gpr t 6 + 0) 4 := by
      rw [buf]; exact layout.output t h.mem
    obtain ⟨e,w⟩ := x43ee h.toSite store
    have mem : e.external = hexStores s 4 (some v) := by
      rw [w.mem,buf,val,h.mem,hexStores]
    have step : Binary.Site hexCode e 0x43f0 :=
      ⟨w.ready,w.rip,h.wide,(layout.restore 4 (by decide) (some v) e mem).1⟩
    obtain ⟨f,pf,gf⟩ := x43f0 (CertCursor.start step)
    obtain ⟨u,pu,gu⟩ := x43f5 pf
    refine ⟨u,pu.toSite,(h.path.join (w.toPutBlock.path (i := 0x43ee) h.toSite.start)).join pu.route,
      h.cert.join (.cons w.cert pu.cert),pu.mem.trans mem,?_,?_,?_⟩
    · change gpr u 4 = _
      rw [gu,gf,w.regs]; exact h.sp
    · intro j hj
      have h0 := (show ∀ j ∈ fixedRegs, j ≠ 0 by decide) j hj
      rw [gu,gf,w.regs,setReg,ite_eq_right h0,h.fixed j hj]
    · rw [gu,gf]; rfl

theorem hex4_ret {raw : Bytes} (h : Binary.Site hexCode s 0x4386) (layout : HexLayout s raw)
    (safe : SafeReturn (stackTop s)) :
    ∃ t, HexReturn s t raw ∧ CertWalk s t := by

  obtain ⟨u,pu,stable,cur,zero⟩ := testLength layout h
  by_cases short : raw.length < 4
  · rw [ite_eq_left short] at pu
    have saved : ∀ j ∈ preserved, gpr u j = gpr s j := by
      intro j hj
      obtain ⟨x,y,z⟩ := (show ∀ j ∈ preserved, j ≠ 0 ∧ j ≠ 1 ∧ j ≠ 2 by decide) j hj
      exact stable j x y z
    have sp : stackPtr u = stackPtr s := stable 4 (by decide) (by decide) (by decide)
    have top : stackTop u = stackTop s := by
      change memLoad u.external (stackPtr u) 64 = _
      rw [pu.mem,sp]; rfl
    have rd : DataReadable u (stackPtr u) 8 := by
      rw [sp]; exact layout.returnReadable.of_external_eq pu.mem
    have tar : (stackTop u).toNat < memoryLimit σ := by rw [top]; exact layout.target
    obtain ⟨t,r⟩ := ret pu.toSite rd tar rfl rfl
    have edge := certRecord pu.toSite (ret_effect_step_data 0x1000043fa)
      (ret_effect_exact_data 0x1000043fa) ⟨⟨pu.rip,rd⟩,tar⟩ rfl rfl r.step
      (by rw [r.rip,top]; exact safe.edge _)
    refine ⟨t,⟨pu.route.join (.cons (by rw [Member,pu.rip]; decide) r.step (.nil _)),
      r.ready,r.rip.trans top,by rw [r.rsp,sp],?_,?_,?_⟩,pu.cert.join (.one edge)⟩
    · intro j hj
      have clean : ∀ j ∈ preserved, j ∉ ([4] : List Reg) := by decide
      exact (r.keep j (clean j hj)).trans (saved j hj)
    · rw [finalHexMemory,ite_eq_left short]; exact r.mem.trans pu.mem
    · rw [← hex4_eq,hex4_short short]; exact (r.keep.dword 0 (by decide)).trans zero
  rw [ite_eq_right short] at pu
  obtain ⟨a,start⟩ := hexStart layout pu stable cur
  obtain ⟨b,done⟩ := fourDigits layout start (Nat.le_of_not_lt short)
  obtain ⟨c,pc⟩ := hexOutput layout done
  obtain ⟨_,slot,ra,bp,tar⟩ := layout.restore _ done.le _ c pc.mem
  have top : stackTop c = gpr s 5 := by
    change memLoad c.external (stackPtr c) 64 = _
    rw [pc.sp,bp]
  obtain ⟨d,rd,ip,pop⟩ := pc.toSite.popReg (by rw [pc.sp]; exact slot) 0x43fa 5 1
    (pop_r64_effect_step_data 0x1000043f9 0x5d (by decide) (by decide))
    (pop_r64_effect_exact_data 0x1000043f9 0x5d (by decide)) rfl rfl rfl
  have sp : stackPtr d = stackPtr s := by
    rw [pop.rsp,pc.sp,pushAddr]
    exact BitVec.sub_add_cancel _ _
  have target : stackTop d = stackTop s := by
    change memLoad d.external (stackPtr d) 64 = _
    rw [pop.mem,sp,tar]
  have ds : Binary.Site hexCode d 0x43fa :=
    ⟨rd,ip,h.wide,CodeIn.of_external_eq pop.mem pc.text⟩
  obtain ⟨t,r⟩ := ret ds (by rw [sp]; exact ra.of_external_eq pop.mem)
    (by rw [target]; exact layout.target) rfl rfl
  have path : LocalPath hexCode s t :=
    pc.path.join (.cons (by rw [Member,pc.rip]; decide) pop.step
       (.cons (by rw [Member,ip]; decide) r.step (.nil _)))
  have leave := certRecord pc.toSite
    (pop_r64_effect_step_data 0x1000043f9 0x5d (by decide) (by decide))
    (pop_r64_effect_exact_data 0x1000043f9 0x5d (by decide))
    ⟨pc.rip,by rw [pc.sp]; exact slot⟩ rfl rfl pop.step (by rw [ip]; decide)
  have back := certRecord ds (ret_effect_step_data 0x1000043fa) (ret_effect_exact_data 0x1000043fa)
    ⟨⟨ip,by rw [sp]; exact ra.of_external_eq pop.mem⟩,by rw [target]; exact layout.target⟩
    rfl rfl r.step (by rw [r.rip,target]; exact safe.edge _)
  refine ⟨t,⟨path,r.ready,r.rip.trans target,by rw [r.rsp,sp],?_,?_,?_⟩,
    pc.cert.join (.cons leave (.one back))⟩
  · intro j hj
    obtain ⟨notsp,other⟩ := (show ∀ j ∈ preserved, j ≠ 4 ∧ (j = 5 ∨ j ∈ fixedRegs) by decide) j hj
    rw [r.keep j (by simpa using notsp)]
    by_cases isbp : j = 5
    · subst j; exact pop.set.trans top
    · rw [pop.keep j (by simp; exact ⟨notsp,isbp⟩),pc.saved j (other.resolve_left isbp)]
  · rw [finalHexMemory,ite_eq_right short,r.mem,pop.mem,pc.mem]
  · rw [dword,r.keep 0 (by decide),pop.keep 0 (by decide),pc.value,← hex4_eq,HexResult.result]
    cases (hex4 raw).written <;> rfl

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked.Hex

namespace JobChannel.HTTPS.Agent.ServiceElf.Decode
open scoped JobChannel.HTTPS.Agent.ServiceElf.Transport.DecoderScope
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open _root_.JobChannel.Harness _root_.JobChannel.Harness.Tools
open ToolsArgs (hex4 HexResult hex4_eq)

theorem highHex4 : HighHex4 := by
  intro σ _ _ _ _ _ _ _ _ s xs loaded ready ip site src lower upper last target safe
  have layout := hexLayout site loaded src lower upper last target
  have wide : 0x100100000 ≤ memoryLimit σ := by
    have := layout.returnReadable.low
    have := site.low
    omega
  obtain ⟨t,r,cert⟩ := Checked.Hex.hex4_ret ⟨ready,ip,wide,loaded.code hexFound⟩ layout safe
  obtain ⟨n,path⟩ := r.path.path
  have change : Changed s.external t.external (HexArea s) := by
    rw [r.mem]
    exact finalChange site xs
  refine ⟨t,n,path,⟨r,change,?_,?_,?_⟩,cert⟩
  · rw [r.mem]; exact finalCur site loaded xs
  · intro n tail ok
    rw [r.mem]
    apply finalValue site loaded
    rw [← hex4_eq,HexResult.result] at ok
    obtain ⟨_,val,pr⟩ := Option.map_eq_some_iff.mp ok
    cases pr
    exact val
  · intro x h
    exact change.keep x (fun w => site.disjoint w h)

end JobChannel.HTTPS.Agent.ServiceElf.Decode
