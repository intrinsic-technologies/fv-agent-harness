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

theorem x3173 (h : CertCursor docInitCode origin s 0x3173) :
    ∃ t, CertCursor docInitCode origin t 0x3177 ∧
      gpr t = setReg (gpr s) 0 ((gpr s 5 + (-96#64))) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3177
    (lea_r64_effect_step 0x100003173 0x48 (by decide) 0 (.base 5 (.d8 0xa0)) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100003173 0x48 (by decide) 0 (.base 5 (.d8 0xa0)) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem x3177 [DataModel σ] (h : Binary.Site docInitCode s 0x3177)
    (w : DataWritable s (gpr s 0 + 0) 8) :
    ∃ t, Checked.PutBlock s t 0x317a (gpr s 0 + 0) (gpr s 14) := by
  refine Checked.putBlock (n := 64) h 0x317a w (gpr s 14)
    (mov_m64_r64_effect_step_data 0x100003177 0x4c (by decide) 6 (.base 0 .none) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x100003177 0x4c (by decide) 6 (.base 0 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM64R64Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM64R64Effect]) rfl)

theorem x317a [DataModel σ] (h : Binary.Site docInitCode s 0x317a)
    (w : DataWritable s (gpr s 0 + 0x8) 8) :
    ∃ t, Checked.PutBlock s t 0x317e (gpr s 0 + 0x8) (gpr s 14) := by
  refine Checked.putBlock (n := 64) h 0x317e w (gpr s 14)
    (mov_m64_r64_effect_step_data 0x10000317a 0x4c (by decide) 6 (.base 0 (.d8 0x8)) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x10000317a 0x4c (by decide) 6 (.base 0 (.d8 0x8)) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM64R64Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM64R64Effect]) rfl)

theorem x317e (h : CertCursor docInitCode origin s 0x317e) :
    ∃ t, CertCursor docInitCode origin t 0x3182 ∧
      gpr t = setReg (gpr s) 9 ((gpr s 14 + (gpr s 11 <<< (0 : Nat)) + 0)) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3182
    (lea_r64_effect_step 0x10000317e 0x4f (by decide) 1 (.sib 14 (some 11) 0 .none) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x10000317e 0x4f (by decide) 1 (.sib 14 (some 11) 0 .none) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 9) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 9,.rip]; simp; exact ne) rfl

theorem x3182 [DataModel σ] (h : Binary.Site docInitCode s 0x3182)
    (w : DataWritable s (gpr s 0 + 0x10) 8) :
    ∃ t, Checked.PutBlock s t 0x3186 (gpr s 0 + 0x10) (gpr s 9) := by
  refine Checked.putBlock (n := 64) h 0x3186 w (gpr s 9)
    (mov_m64_r64_effect_step_data 0x100003182 0x4c (by decide) 1 (.base 0 (.d8 0x10)) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x100003182 0x4c (by decide) 1 (.base 0 (.d8 0x10)) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM64R64Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM64R64Effect]) rfl)

theorem x3186 (h : CertCursor docInitCode origin s 0x3186) :
    ∃ t, CertCursor docInitCode origin t 0x3188 ∧
      gpr t = setReg (gpr s) 0 ((dword s 0 ^^^ dword s 0).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3188
    (xor_r32_r32_effect_step 0x100003186 0xc0 (by decide))
    (xor_r32_r32_effect_exact 0x100003186 0xc0 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem x3188 [DataModel σ] (h : Binary.Site docInitCode s 0x3188)
    (w : DataWritable s (gpr s 5 + (-72#64)) 8) :
    ∃ t, Checked.PutBlock s t 0x318c (gpr s 5 + (-72#64)) (gpr s 0) := by
  refine Checked.putBlock (n := 64) h 0x318c w (gpr s 0)
    (mov_m64_r64_effect_step_data 0x100003188 0x48 (by decide) 0 (.base 5 (.d8 0xb8)) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x100003188 0x48 (by decide) 0 (.base 5 (.d8 0xb8)) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM64R64Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM64R64Effect]) rfl)

theorem x318c (h : CertCursor docInitCode origin s 0x318c) :
    ∃ t, CertCursor docInitCode origin t 0x3191 ∧
      gpr t = setReg (gpr s) 0 (((0x1 : BitVec 32)).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3191
    (mov_r32_imm32_effect_step 0x10000318c 0xb8 (by decide) 0x1)
    (mov_r32_imm32_effect_exact 0x10000318c 0xb8 (by decide) 0x1)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem x3191 [DataModel σ] (h : Binary.Site docInitCode s 0x3191)
    (w : DataWritable s (gpr s 5 + (-48#64)) 8) :
    ∃ t, Checked.PutBlock s t 0x3195 (gpr s 5 + (-48#64)) (gpr s 0) := by
  refine Checked.putBlock (n := 64) h 0x3195 w (gpr s 0)
    (mov_m64_r64_effect_step_data 0x100003191 0x48 (by decide) 0 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x100003191 0x48 (by decide) 0 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM64R64Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM64R64Effect]) rfl)

theorem x3195 (h : CertCursor docInitCode origin s 0x3195) :
    ∃ t, CertCursor docInitCode origin t 0x319c ∧
      gpr t = setReg (gpr s) 10 (0x1008a7750) := by
  obtain ⟨t,go,e⟩ := certExec h 0x319c
    (lea_r64_effect_step 0x100003195 0x4c (by decide) 2 (.rip 0x8a45b4) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100003195 0x4c (by decide) 2 (.rip 0x8a45b4) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 10) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 10,.rip]; simp; exact ne) rfl

theorem x319c (h : CertCursor docInitCode origin s 0x319c) :
    ∃ t, CertCursor docInitCode origin t 0x319f ∧
      gpr t = setReg (gpr s) 0 (gpr s 14) := by
  obtain ⟨t,go,e⟩ := certExec h 0x319f
    (mov_r64_r64_effect_step 0x10000319c 0x4c 0xf0 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x10000319c 0x4c 0xf0 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem x319f (h : CertCursor docInitCode origin s 0x319f) :
    ∃ t, CertCursor docInitCode origin t 0x31a2 ∧
      gpr t = gpr s ∧
      cond t 3 = !decide ((gpr s 0).toNat < (gpr s 9).toNat) := by
  obtain ⟨t,go,e⟩ := certExec h 0x31a2
    (cmp_r64_r64_effect_step 0x10000319f 0x4c 0xc8 (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x10000319f 0x4c 0xc8 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (gpr s 0) (gpr s 9) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_3,f,Refine.cmpSpec_CF]

theorem x31a2 [DataModel σ] (h : CertCursor docInitCode origin s 0x31a2) :
    ∃ t, CertCursor docInitCode origin t (if cond s 3 then 0x31c9 else 0x31a4) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 3 then 0x31c9 else 0x31a4)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000031a2)
      (jcc_rel8_effect_step 0x1000031a2 3 0x25) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000031a2)
      (jcc_rel8_effect_exact 0x1000031a2 3 0x25) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 3 then pcAt 0x31c9 else pcAt 0x31a4) = _; cases cond s 3 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x31a4 [DataModel σ] (h : CertCursor docInitCode origin s 0x31a4) (rd : DataReadable s (gpr s 5 + (-72#64)) 8) :
    ∃ t, CertCursor docInitCode origin t 0x31a8 ∧
      gpr t = setReg (gpr s) 7 (memLoad s.external (gpr s 5 + (-72#64)) 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x31a8
    (mov_r64_m64_effect_step_data 0x1000031a4 0x48 (by decide) 7 (.base 5 (.d8 0xb8)) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x1000031a4 0x48 (by decide) 7 (.base 5 (.d8 0xb8)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem x31c9 [DataModel σ] (h : CertCursor docInitCode origin s 0x31c9) (rd : DataReadable s (gpr s 5 + (-72#64)) 8) :
    ∃ t, CertCursor docInitCode origin t 0x31cd ∧
      gpr t = setReg (gpr s) 7 (memLoad s.external (gpr s 5 + (-72#64)) 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x31cd
    (mov_r64_m64_effect_step_data 0x1000031c9 0x48 (by decide) 7 (.base 5 (.d8 0xb8)) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x1000031c9 0x48 (by decide) 7 (.base 5 (.d8 0xb8)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem x31cd (h : CertCursor docInitCode origin s 0x31cd) :
    ∃ t, CertCursor docInitCode origin t 0x31cf ∧
      gpr t = gpr s ∧
      cond t 4 = (dword s 7 == 0) := by
  obtain ⟨t,go,e⟩ := certExec h 0x31cf
    (test_r32_r32_effect_step 0x1000031cd 0xff (by decide))
    (test_r32_r32_effect_exact 0x1000031cd 0xff (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((dword s 7 &&& dword s 7) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,f,BitVec.and_self]

theorem x31cf [DataModel σ] (h : CertCursor docInitCode origin s 0x31cf) :
    ∃ t, CertCursor docInitCode origin t (if cond s 4 then 0x3335 else 0x31d5) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 4 then 0x3335 else 0x31d5)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000031cf)
      (jcc_rel32_effect_step 0x1000031cf 4 0x160) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000031cf)
      (jcc_rel32_effect_exact 0x1000031cf 4 0x160) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x3335 else pcAt 0x31d5) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x31d5 (h : CertCursor docInitCode origin s 0x31d5) :
    ∃ t, CertCursor docInitCode origin t 0x31d8 ∧
      gpr t = setReg (gpr s) 2 (((gpr s 7 + (-1#64)).setWidth 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x31d8
    (lea_r32_effect_step 0x1000031d5 2 (.base 7 (.d8 0xff)) (by decide) (by decide) (by decide))
    (lea_r32_effect_exact 0x1000031d5 2 (.base 7 (.d8 0xff)) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem x31d8 [DataModel σ] (h : CertCursor docInitCode origin s 0x31d8) (rd : DataReadable s (gpr s 5 + (gpr s 2 <<< (2 : Nat)) + (-480#64)) 4) :
    ∃ t, CertCursor docInitCode origin t 0x31e0 ∧
      gpr t = setReg (gpr s) 12 ((memLoad s.external (gpr s 5 + (gpr s 2 <<< (2 : Nat)) + (-480#64)) 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x31e0
    (mov_r32_m32_effect_step_data 0x1000031d8 0x44 (by decide) 4 (.sib 5 (some 2) 2 (.d32 0xfffffe20)) (by decide) (by decide) (by decide))
    (mov_r32_m32_effect_exact_data 0x1000031d8 0x44 (by decide) 4 (.sib 5 (some 2) 2 (.d32 0xfffffe20)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 12) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 12,.rip]; simp; exact ne) rfl

theorem x31e0 (h : CertCursor docInitCode origin s 0x31e0) :
    ∃ t, CertCursor docInitCode origin t 0x31e4 ∧
      gpr t = setReg (gpr s) 2 ((gpr s 12 + (gpr s 12 <<< (2 : Nat)) + 0)) := by
  obtain ⟨t,go,e⟩ := certExec h 0x31e4
    (lea_r64_effect_step 0x1000031e0 0x4b (by decide) 2 (.sib 12 (some 12) 2 .none) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x1000031e0 0x4b (by decide) 2 (.sib 12 (some 12) 2 .none) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem x31e4 [DataModel σ] (h : CertCursor docInitCode origin s 0x31e4) (rd : DataReadable s (gpr s 10 + (gpr s 2 <<< (2 : Nat)) + 0) 4) :
    ∃ t, CertCursor docInitCode origin t 0x31e9 ∧
      gpr t = gpr s ∧
      cond t 5 = !(memLoad s.external (gpr s 10 + (gpr s 2 <<< (2 : Nat)) + 0) 32 == (0x1 : BitVec 32)) := by
  obtain ⟨t,go,e⟩ := certExec h 0x31e9
    (cmp_m32_imm8_rex_effect_step_data 0x1000031e4 0x41 (by decide) (.sib 10 (some 2) 2 .none) (by decide) (by decide) (by decide) 0x1)
    (cmp_m32_imm8_rex_effect_exact_data 0x1000031e4 0x41 (by decide) (.sib 10 (some 2) 2 .none) (by decide) (by decide) (by decide) 0x1)
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (memLoad s.external (gpr s 10 + (gpr s 2 <<< (2 : Nat)) + 0) 32) ((0x1 : BitVec 32)) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

theorem x31e9 [DataModel σ] (h : CertCursor docInitCode origin s 0x31e9) :
    ∃ t, CertCursor docInitCode origin t (if cond s 5 then 0x3335 else 0x31ef) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 5 then 0x3335 else 0x31ef)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000031e9)
      (jcc_rel32_effect_step 0x1000031e9 5 0x146) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000031e9)
      (jcc_rel32_effect_exact 0x1000031e9 5 0x146) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0x3335 else pcAt 0x31ef) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

end DocSteps

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked
