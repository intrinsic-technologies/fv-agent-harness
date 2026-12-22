import Harness.Proofs.HighResponseFrame
import Harness.Proofs.ProcessService.HighHistoryFrame

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

namespace JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked.ProjectItem
open Transport
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open _root_.JobChannel.Harness

variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u origin : X86.State σ}

theorem step3b26 (h : CertCursor callCode origin s 0x3b26) :
    ∃ t, CertCursor callCode origin t 0x3b2d ∧
      gpr t = gpr s ∧
      cond t 5 = !(dword s 14 == (0x1c000 : BitVec 32)) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3b2d
    (cmp_r32_imm32_rex_effect_step 0x100003b26 0x41 0xfe 0x1c000 (by decide) (by decide) (by decide))
    (cmp_r32_imm32_rex_effect_exact 0x100003b26 0x41 0xfe 0x1c000 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 14) ((0x1c000 : BitVec 32)) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

theorem step3b2d [DataModel σ] (h : CertCursor callCode origin s 0x3b2d) :
    ∃ t, CertCursor callCode origin t (if cond s 5 then 0x3fa9 else 0x3b33) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 5 then 0x3fa9 else 0x3b33)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100003b2d)
      (jcc_rel32_effect_step 0x100003b2d 5 0x476) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100003b2d)
      (jcc_rel32_effect_exact 0x100003b2d 5 0x476) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0x3fa9 else pcAt 0x3b33) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem step3b33 [DataModel σ] (h : CertCursor callCode origin s 0x3b33) (rd : DataReadable s (gpr s 5 + (-168#64)) 4) :
    ∃ t, CertCursor callCode origin t 0x3b39 ∧
      gpr t = setReg (gpr s) 0 ((memLoad s.external (gpr s 5 + (-168#64)) 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3b39
    (mov_r32_m32_low_effect_step_data 0x100003b33 0 (.base 5 (.d32 0xffffff58)) (by decide) (by decide) (by decide))
    (mov_r32_m32_low_effect_exact_data 0x100003b33 0 (.base 5 (.d32 0xffffff58)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem step3b39 [DataModel σ] (h : Binary.Site callCode s 0x3b39)
    (w : DataWritable s (gpr s 5 + (-128#64)) 8) :
    ∃ t, Checked.PutBlock s t 0x3b3d (gpr s 5 + (-128#64)) (gpr s 0) := by
  refine Checked.putBlock (n := 64) h 0x3b3d w (gpr s 0)
    (mov_m64_r64_effect_step_data 0x100003b39 0x48 (by decide) 0 (.base 5 (.d8 0x80)) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x100003b39 0x48 (by decide) 0 (.base 5 (.d8 0x80)) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM64R64Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM64R64Effect]) rfl)

theorem step3b3d (h : CertCursor callCode origin s 0x3b3d) :
    ∃ t, CertCursor callCode origin t 0x3b41 ∧
      gpr t = setReg (gpr s) 14 ((gpr s 0 + (gpr s 0 <<< (2 : Nat)) + 0)) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3b41
    (lea_r64_effect_step 0x100003b3d 0x4c (by decide) 6 (.sib 0 (some 0) 2 .none) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100003b3d 0x4c (by decide) 6 (.sib 0 (some 0) 2 .none) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 14) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 14,.rip]; simp; exact ne) rfl

theorem step3b41 [DataModel σ] (h : CertCursor callCode origin s 0x3b41) (rd : DataReadable s (gpr s 12 + (gpr s 14 <<< (2 : Nat)) + 0) 4) :
    ∃ t, CertCursor callCode origin t 0x3b46 ∧
      gpr t = gpr s ∧
      cond t 5 = !(memLoad s.external (gpr s 12 + (gpr s 14 <<< (2 : Nat)) + 0) 32 == (0x3 : BitVec 32)) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3b46
    (cmp_m32_imm8_rex_effect_step_data 0x100003b41 0x43 (by decide) (.sib 12 (some 14) 2 .none) (by decide) (by decide) (by decide) 0x3)
    (cmp_m32_imm8_rex_effect_exact_data 0x100003b41 0x43 (by decide) (.sib 12 (some 14) 2 .none) (by decide) (by decide) (by decide) 0x3)
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (memLoad s.external (gpr s 12 + (gpr s 14 <<< (2 : Nat)) + 0) 32) ((0x3 : BitVec 32)) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

theorem step3b46 [DataModel σ] (h : CertCursor callCode origin s 0x3b46) :
    ∃ t, CertCursor callCode origin t (if cond s 5 then 0x3fa9 else 0x3b4c) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 5 then 0x3fa9 else 0x3b4c)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100003b46)
      (jcc_rel32_effect_step 0x100003b46 5 0x45d) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100003b46)
      (jcc_rel32_effect_exact 0x100003b46 5 0x45d) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0x3fa9 else pcAt 0x3b4c) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem step3b4c [DataModel σ] (h : CertCursor callCode origin s 0x3b4c) (rd : DataReadable s (gpr s 12 + (gpr s 14 <<< (2 : Nat)) + 0xc) 4) :
    ∃ t, CertCursor callCode origin t 0x3b51 ∧
      gpr t = setReg (gpr s) 7 ((memLoad s.external (gpr s 12 + (gpr s 14 <<< (2 : Nat)) + 0xc) 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3b51
    (mov_r32_m32_effect_step_data 0x100003b4c 0x43 (by decide) 7 (.sib 12 (some 14) 2 (.d8 0xc)) (by decide) (by decide) (by decide))
    (mov_r32_m32_effect_exact_data 0x100003b4c 0x43 (by decide) 7 (.sib 12 (some 14) 2 (.d8 0xc)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem step3b51 (h : CertCursor callCode origin s 0x3b51) :
    ∃ t, CertCursor callCode origin t 0x3b58 ∧
      gpr t = setReg (gpr s) 0 (0x1009e7770) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3b58
    (lea_r64_effect_step 0x100003b51 0x48 (by decide) 0 (.rip 0x9e3c18) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100003b51 0x48 (by decide) 0 (.rip 0x9e3c18) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem step3b58 [DataModel σ] (h : CertCursor callCode origin s 0x3b58) (rd : DataReadable s (gpr s 7 + (gpr s 0 <<< (0 : Nat)) + 0) 1) :
    ∃ t, CertCursor callCode origin t 0x3b5c ∧
      gpr t = gpr s ∧
      cond t 4 = (memLoad s.external (gpr s 7 + (gpr s 0 <<< (0 : Nat)) + 0) 8 == (0x0 : BitVec 8)) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3b5c
    (cmp_m8_imm8_effect_step_data 0x100003b58 (.sib 7 (some 0) 0 .none) (by decide) (by decide) (by decide) 0x0)
    (cmp_m8_imm8_effect_exact_data 0x100003b58 (.sib 7 (some 0) 0 .none) (by decide) (by decide) (by decide) 0x0)
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (memLoad s.external (gpr s 7 + (gpr s 0 <<< (0 : Nat)) + 0) 8) ((0x0 : BitVec 8)) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF]

theorem step3b5c [DataModel σ] (h : CertCursor callCode origin s 0x3b5c) :
    ∃ t, CertCursor callCode origin t (if cond s 4 then 0x3fa9 else 0x3b62) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 4 then 0x3fa9 else 0x3b62)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100003b5c)
      (jcc_rel32_effect_step 0x100003b5c 4 0x447) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100003b5c)
      (jcc_rel32_effect_exact 0x100003b5c 4 0x447) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x3fa9 else pcAt 0x3b62) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem step3b62 [DataModel σ] (h : CertCursor callCode origin s 0x3b62) (rd : DataReadable s (gpr s 5 + (-164#64)) 4) :
    ∃ t, CertCursor callCode origin t 0x3b69 ∧
      gpr t = setReg (gpr s) 13 ((memLoad s.external (gpr s 5 + (-164#64)) 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3b69
    (mov_r32_m32_effect_step_data 0x100003b62 0x44 (by decide) 5 (.base 5 (.d32 0xffffff5c)) (by decide) (by decide) (by decide))
    (mov_r32_m32_effect_exact_data 0x100003b62 0x44 (by decide) 5 (.base 5 (.d32 0xffffff5c)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 13) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 13,.rip]; simp; exact ne) rfl

theorem step3b69 [DataModel σ] (h : CertCursor callCode origin s 0x3b69) (rd : DataReadable s (gpr s 5 + (-160#64)) 4) :
    ∃ t, CertCursor callCode origin t 0x3b6f ∧
      gpr t = setReg (gpr s) 0 ((memLoad s.external (gpr s 5 + (-160#64)) 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3b6f
    (mov_r32_m32_low_effect_step_data 0x100003b69 0 (.base 5 (.d32 0xffffff60)) (by decide) (by decide) (by decide))
    (mov_r32_m32_low_effect_exact_data 0x100003b69 0 (.base 5 (.d32 0xffffff60)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem step3b6f [DataModel σ] (h : Binary.Site callCode s 0x3b6f)
    (w : DataWritable s (gpr s 5 + (-136#64)) 8) :
    ∃ t, Checked.PutBlock s t 0x3b76 (gpr s 5 + (-136#64)) (gpr s 0) := by
  refine Checked.putBlock (n := 64) h 0x3b76 w (gpr s 0)
    (mov_m64_r64_effect_step_data 0x100003b6f 0x48 (by decide) 0 (.base 5 (.d32 0xffffff78)) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x100003b6f 0x48 (by decide) 0 (.base 5 (.d32 0xffffff78)) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM64R64Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM64R64Effect]) rfl)

theorem step3b76 (h : CertCursor callCode origin s 0x3b76) :
    ∃ t, CertCursor callCode origin t 0x3b7d ∧
      gpr t = setReg (gpr s) 0 (0x1009e7770) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3b7d
    (lea_r64_effect_step 0x100003b76 0x48 (by decide) 0 (.rip 0x9e3bf3) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100003b76 0x48 (by decide) 0 (.rip 0x9e3bf3) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem step3b7d (h : CertCursor callCode origin s 0x3b7d) :
    ∃ t, CertCursor callCode origin t 0x3b80 ∧
      gpr t = setReg (gpr s) 7 (gpr s 7 + gpr s 0) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3b80
    (add_r64_r64_effect_step 0x100003b7d 0x48 0xc7 (by decide) (by decide))
    (add_r64_r64_effect_exact 0x100003b7d 0x48 0xc7 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.flags,.rip]; simp; exact ne) rfl

theorem step3b80 [DataModel σ] [StackModel σ] (h : Binary.Site callCode s 0x3b80)
    (w : DataWritable s (pushAddr s) 8) : ∃ t, Pushed s t 0xc8 (pcAt 0x3b85) ∧ CertStep s t :=
  Checked.direct h w 0xc8 0x3b85 0xffffc543 rfl rfl rfl rfl (by decide)

theorem step3b85 (h : CertCursor callCode origin s 0x3b85) :
    ∃ t, CertCursor callCode origin t 0x3b89 ∧
      gpr t = gpr s ∧
      cond t 7 = !decide ((gpr s 0).toNat ≤ ((0x40 : Word)).toNat) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3b89
    (cmp_r64_imm8_effect_step 0x100003b85 0x48 0xf8 0x40 (by decide) (by decide) (by decide))
    (cmp_r64_imm8_effect_exact 0x100003b85 0x48 0xf8 0x40 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (gpr s 0) ((0x40 : Word)) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_7,f,Refine.cmpSpec_CF,cmpSpec_ZF,Refine.toNat_lt_or_beq]

theorem step3b89 [DataModel σ] (h : CertCursor callCode origin s 0x3b89) :
    ∃ t, CertCursor callCode origin t (if cond s 7 then 0x3fa9 else 0x3b8f) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 7 then 0x3fa9 else 0x3b8f)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100003b89)
      (jcc_rel32_effect_step 0x100003b89 7 0x41a) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100003b89)
      (jcc_rel32_effect_exact 0x100003b89 7 0x41a) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 7 then pcAt 0x3fa9 else pcAt 0x3b8f) = _; cases cond s 7 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem step3b8f [DataModel σ] (h : CertCursor callCode origin s 0x3b8f) (rd : DataReadable s (gpr s 5 + (-136#64)) 8) :
    ∃ t, CertCursor callCode origin t 0x3b96 ∧
      gpr t = setReg (gpr s) 0 (memLoad s.external (gpr s 5 + (-136#64)) 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3b96
    (mov_r64_m64_effect_step_data 0x100003b8f 0x48 (by decide) 0 (.base 5 (.d32 0xffffff78)) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x100003b8f 0x48 (by decide) 0 (.base 5 (.d32 0xffffff78)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem step3b96 (h : CertCursor callCode origin s 0x3b96) :
    ∃ t, CertCursor callCode origin t 0x3b9a ∧
      gpr t = setReg (gpr s) 0 ((gpr s 0 + (gpr s 0 <<< (2 : Nat)) + 0)) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3b9a
    (lea_r64_effect_step 0x100003b96 0x48 (by decide) 0 (.sib 0 (some 0) 2 .none) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100003b96 0x48 (by decide) 0 (.sib 0 (some 0) 2 .none) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem step3b9a [DataModel σ] (h : CertCursor callCode origin s 0x3b9a) (rd : DataReadable s (gpr s 12 + (gpr s 0 <<< (2 : Nat)) + 0) 4) :
    ∃ t, CertCursor callCode origin t 0x3b9f ∧
      gpr t = gpr s ∧
      cond t 5 = !(memLoad s.external (gpr s 12 + (gpr s 0 <<< (2 : Nat)) + 0) 32 == (0x3 : BitVec 32)) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3b9f
    (cmp_m32_imm8_rex_effect_step_data 0x100003b9a 0x41 (by decide) (.sib 12 (some 0) 2 .none) (by decide) (by decide) (by decide) 0x3)
    (cmp_m32_imm8_rex_effect_exact_data 0x100003b9a 0x41 (by decide) (.sib 12 (some 0) 2 .none) (by decide) (by decide) (by decide) 0x3)
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (memLoad s.external (gpr s 12 + (gpr s 0 <<< (2 : Nat)) + 0) 32) ((0x3 : BitVec 32)) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

theorem step3b9f [DataModel σ] (h : CertCursor callCode origin s 0x3b9f) :
    ∃ t, CertCursor callCode origin t (if cond s 5 then 0x3fa9 else 0x3ba5) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 5 then 0x3fa9 else 0x3ba5)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100003b9f)
      (jcc_rel32_effect_step 0x100003b9f 5 0x404) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100003b9f)
      (jcc_rel32_effect_exact 0x100003b9f 5 0x404) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0x3fa9 else pcAt 0x3ba5) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem step3ba5 [DataModel σ] (h : CertCursor callCode origin s 0x3ba5) (rd : DataReadable s (gpr s 12 + (gpr s 0 <<< (2 : Nat)) + 0xc) 4) :
    ∃ t, CertCursor callCode origin t 0x3baa ∧
      gpr t = setReg (gpr s) 7 ((memLoad s.external (gpr s 12 + (gpr s 0 <<< (2 : Nat)) + 0xc) 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3baa
    (mov_r32_m32_effect_step_data 0x100003ba5 0x41 (by decide) 7 (.sib 12 (some 0) 2 (.d8 0xc)) (by decide) (by decide) (by decide))
    (mov_r32_m32_effect_exact_data 0x100003ba5 0x41 (by decide) 7 (.sib 12 (some 0) 2 (.d8 0xc)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem step3baa (h : CertCursor callCode origin s 0x3baa) :
    ∃ t, CertCursor callCode origin t 0x3bb1 ∧
      gpr t = setReg (gpr s) 0 (0x1009e7770) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3bb1
    (lea_r64_effect_step 0x100003baa 0x48 (by decide) 0 (.rip 0x9e3bbf) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100003baa 0x48 (by decide) 0 (.rip 0x9e3bbf) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem step3bb1 [DataModel σ] (h : CertCursor callCode origin s 0x3bb1) (rd : DataReadable s (gpr s 7 + (gpr s 0 <<< (0 : Nat)) + 0) 1) :
    ∃ t, CertCursor callCode origin t 0x3bb5 ∧
      gpr t = gpr s ∧
      cond t 4 = (memLoad s.external (gpr s 7 + (gpr s 0 <<< (0 : Nat)) + 0) 8 == (0x0 : BitVec 8)) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3bb5
    (cmp_m8_imm8_effect_step_data 0x100003bb1 (.sib 7 (some 0) 0 .none) (by decide) (by decide) (by decide) 0x0)
    (cmp_m8_imm8_effect_exact_data 0x100003bb1 (.sib 7 (some 0) 0 .none) (by decide) (by decide) (by decide) 0x0)
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (memLoad s.external (gpr s 7 + (gpr s 0 <<< (0 : Nat)) + 0) 8) ((0x0 : BitVec 8)) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF]

theorem step3bb5 [DataModel σ] (h : CertCursor callCode origin s 0x3bb5) :
    ∃ t, CertCursor callCode origin t (if cond s 4 then 0x3fa9 else 0x3bbb) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 4 then 0x3fa9 else 0x3bbb)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100003bb5)
      (jcc_rel32_effect_step 0x100003bb5 4 0x3ee) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100003bb5)
      (jcc_rel32_effect_exact 0x100003bb5 4 0x3ee) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x3fa9 else pcAt 0x3bbb) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem step3bbb (h : CertCursor callCode origin s 0x3bbb) :
    ∃ t, CertCursor callCode origin t 0x3bc2 ∧
      gpr t = setReg (gpr s) 0 (0x1009e7770) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3bc2
    (lea_r64_effect_step 0x100003bbb 0x48 (by decide) 0 (.rip 0x9e3bae) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100003bbb 0x48 (by decide) 0 (.rip 0x9e3bae) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem step3bc2 (h : CertCursor callCode origin s 0x3bc2) :
    ∃ t, CertCursor callCode origin t 0x3bc5 ∧
      gpr t = setReg (gpr s) 7 (gpr s 7 + gpr s 0) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3bc5
    (add_r64_r64_effect_step 0x100003bc2 0x48 0xc7 (by decide) (by decide))
    (add_r64_r64_effect_exact 0x100003bc2 0x48 0xc7 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.flags,.rip]; simp; exact ne) rfl

theorem step3bc5 [DataModel σ] [StackModel σ] (h : Binary.Site callCode s 0x3bc5)
    (w : DataWritable s (pushAddr s) 8) : ∃ t, Pushed s t 0xc8 (pcAt 0x3bca) ∧ CertStep s t :=
  Checked.direct h w 0xc8 0x3bca 0xffffc4fe rfl rfl rfl rfl (by decide)

theorem step3bca (h : CertCursor callCode origin s 0x3bca) :
    ∃ t, CertCursor callCode origin t 0x3bd0 ∧
      gpr t = gpr s ∧
      cond t 7 = !decide ((gpr s 0).toNat ≤ ((0x10000 : Word)).toNat) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3bd0
    (cmp_rax_imm32_effect_step 0x100003bca 0x48 0x10000 (by decide))
    (cmp_rax_imm32_effect_exact 0x100003bca 0x48 0x10000 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (gpr s 0) ((0x10000 : Word)) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_7,f,Refine.cmpSpec_CF,cmpSpec_ZF,Refine.toNat_lt_or_beq]

theorem step3bd0 [DataModel σ] (h : CertCursor callCode origin s 0x3bd0) :
    ∃ t, CertCursor callCode origin t (if cond s 7 then 0x3fa9 else 0x3bd6) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 7 then 0x3fa9 else 0x3bd6)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100003bd0)
      (jcc_rel32_effect_step 0x100003bd0 7 0x3d3) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100003bd0)
      (jcc_rel32_effect_exact 0x100003bd0 7 0x3d3) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 7 then pcAt 0x3fa9 else pcAt 0x3bd6) = _; cases cond s 7 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem step3bd6 (h : CertCursor callCode origin s 0x3bd6) :
    ∃ t, CertCursor callCode origin t 0x3bda ∧
      gpr t = setReg (gpr s) 0 ((gpr s 12 + (gpr s 14 <<< (2 : Nat)) + 0)) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3bda
    (lea_r64_effect_step 0x100003bd6 0x4b (by decide) 0 (.sib 12 (some 14) 2 .none) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100003bd6 0x4b (by decide) 0 (.sib 12 (some 14) 2 .none) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem step3bda (h : CertCursor callCode origin s 0x3bda) :
    ∃ t, CertCursor callCode origin t 0x3bde ∧
      gpr t = setReg (gpr s) 0 (gpr s 0 + 0xc) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3bde
    (add_r64_imm8_effect_step 0x100003bda 0x48 0xc0 0xc (by decide) (by decide) (by decide))
    (add_r64_imm8_effect_exact 0x100003bda 0x48 0xc0 0xc (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem step3bde [DataModel σ] (h : CertCursor callCode origin s 0x3bde) (rd : DataReadable s (gpr s 0 + 0) 4) :
    ∃ t, CertCursor callCode origin t 0x3be0 ∧
      gpr t = setReg (gpr s) 1 ((memLoad s.external (gpr s 0 + 0) 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3be0
    (mov_r32_m32_low_effect_step_data 0x100003bde 1 (.base 0 .none) (by decide) (by decide) (by decide))
    (mov_r32_m32_low_effect_exact_data 0x100003bde 1 (.base 0 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem step3be0 (h : CertCursor callCode origin s 0x3be0) :
    ∃ t, CertCursor callCode origin t 0x3be7 ∧
      gpr t = setReg (gpr s) 0 (0x1009e7770) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3be7
    (lea_r64_effect_step 0x100003be0 0x48 (by decide) 0 (.rip 0x9e3b89) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100003be0 0x48 (by decide) 0 (.rip 0x9e3b89) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem step3be7 [DataModel σ] (h : CertCursor callCode origin s 0x3be7) (rd : DataReadable s (gpr s 1 + (gpr s 0 <<< (0 : Nat)) + 0) 1) :
    ∃ t, CertCursor callCode origin t 0x3bea ∧
      gpr t = setReg (gpr s) 0 (mergeGPR 8 (memLoad s.external (gpr s 1 + (gpr s 0 <<< (0 : Nat)) + 0) 8) (gpr s 0)) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3bea
    (mov_r8_m8_effect_step_data 0x100003be7 0 (by decide) (.sib 1 (some 0) 0 .none) (by decide) (by decide) (by decide))
    (mov_r8_m8_effect_exact_data 0x100003be7 0 (by decide) (.sib 1 (some 0) 0 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem step3bea (h : CertCursor callCode origin s 0x3bea) :
    ∃ t, CertCursor callCode origin t 0x3bec ∧
      gpr t = gpr s ∧
      cond t 4 = (octet s 0 == 0) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3bec
    (test_r8_r8_effect_step 0x100003bea 0xc0 (by decide) (by decide) (by decide))
    (test_r8_r8_effect_exact 0x100003bea 0xc0 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((octet s 0 &&& octet s 0) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,f,BitVec.and_self]

theorem step3bec [DataModel σ] (h : CertCursor callCode origin s 0x3bec) :
    ∃ t, CertCursor callCode origin t (if cond s 4 then 0x3c29 else 0x3bee) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 4 then 0x3c29 else 0x3bee)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100003bec)
      (jcc_rel8_effect_step 0x100003bec 4 0x3b) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100003bec)
      (jcc_rel8_effect_exact 0x100003bec 4 0x3b) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x3c29 else pcAt 0x3bee) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem step3bee (h : CertCursor callCode origin s 0x3bee) :
    ∃ t, CertCursor callCode origin t 0x3bf5 ∧
      gpr t = setReg (gpr s) 2 (0x1009e7770) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3bf5
    (lea_r64_effect_step 0x100003bee 0x48 (by decide) 2 (.rip 0x9e3b7b) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100003bee 0x48 (by decide) 2 (.rip 0x9e3b7b) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem step3bf5 (h : CertCursor callCode origin s 0x3bf5) :
    ∃ t, CertCursor callCode origin t 0x3bf8 ∧
      gpr t = setReg (gpr s) 1 (gpr s 1 + gpr s 2) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3bf8
    (add_r64_r64_effect_step 0x100003bf5 0x48 0xd1 (by decide) (by decide))
    (add_r64_r64_effect_exact 0x100003bf5 0x48 0xd1 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl

theorem step3bf8 (h : CertCursor callCode origin s 0x3bf8) :
    ∃ t, CertCursor callCode origin t 0x3bfb ∧
      gpr t = setReg (gpr s) 1 (gpr s 1 + 1) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3bfb
    (inc_r64_effect_step 0x100003bf8 0x48 0xc1 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x100003bf8 0x48 0xc1 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl

theorem step3bfb (h : CertCursor callCode origin s 0x3bfb) :
    ∃ t, CertCursor callCode origin t 0x3bfe ∧
      gpr t = setReg (gpr s) 2 (((gpr s 0 + (-58#64)).setWidth 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3bfe
    (lea_r32_effect_step 0x100003bfb 2 (.base 0 (.d8 0xc6)) (by decide) (by decide) (by decide))
    (lea_r32_effect_exact 0x100003bfb 2 (.base 0 (.d8 0xc6)) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem step3bfe (h : CertCursor callCode origin s 0x3bfe) :
    ∃ t, CertCursor callCode origin t 0x3c01 ∧
      gpr t = gpr s ∧
      cond t 7 = !decide ((octet s 2).toNat ≤ ((0xf5 : BitVec 8)).toNat) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3c01
    (cmp_r8_imm8_effect_step 0x100003bfe 0xfa 0xf5 (by decide) (by decide) (by decide))
    (cmp_r8_imm8_effect_exact 0x100003bfe 0xfa 0xf5 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (octet s 2) ((0xf5 : BitVec 8)) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_7,f,Refine.cmpSpec_CF,cmpSpec_ZF,Refine.toNat_lt_or_beq]

theorem step3c01 [DataModel σ] (h : CertCursor callCode origin s 0x3c01) :
    ∃ t, CertCursor callCode origin t (if cond s 7 then 0x3c20 else 0x3c03) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 7 then 0x3c20 else 0x3c03)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100003c01)
      (jcc_rel8_effect_step 0x100003c01 7 0x1d) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100003c01)
      (jcc_rel8_effect_exact 0x100003c01 7 0x1d) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 7 then pcAt 0x3c20 else pcAt 0x3c03) = _; cases cond s 7 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem step3c03 (h : CertCursor callCode origin s 0x3c03) :
    ∃ t, CertCursor callCode origin t 0x3c05 ∧
      gpr t = setReg (gpr s) 2 ((dword s 0).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3c05
    (mov_r32_r32_effect_step 0x100003c03 0xc2 (by decide))
    (mov_r32_r32_effect_exact 0x100003c03 0xc2 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem step3c05 (h : CertCursor callCode origin s 0x3c05) :
    ∃ t, CertCursor callCode origin t 0x3c08 ∧
      gpr t = setReg (gpr s) 2 (mergeGPR 8 (octet s 2 &&& 0xdf) (gpr s 2)) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3c08
    (and_r8_imm8_effect_step 0x100003c05 0xe2 0xdf (by decide) (by decide) (by decide))
    (and_r8_imm8_effect_exact 0x100003c05 0xe2 0xdf (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.flags,.rip]; simp; exact ne) rfl

theorem step3c08 (h : CertCursor callCode origin s 0x3c08) :
    ∃ t, CertCursor callCode origin t 0x3c0b ∧
      gpr t = setReg (gpr s) 2 (mergeGPR 8 (octet s 2 + 0xa5) (gpr s 2)) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3c0b
    (add_r8_imm8_effect_step 0x100003c08 0xc2 0xa5 (by decide) (by decide) (by decide))
    (add_r8_imm8_effect_exact 0x100003c08 0xc2 0xa5 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.flags,.rip]; simp; exact ne) rfl

theorem step3c0b (h : CertCursor callCode origin s 0x3c0b) :
    ∃ t, CertCursor callCode origin t 0x3c0e ∧
      gpr t = gpr s ∧
      cond t 7 = !decide ((octet s 2).toNat ≤ ((0xe5 : BitVec 8)).toNat) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3c0e
    (cmp_r8_imm8_effect_step 0x100003c0b 0xfa 0xe5 (by decide) (by decide) (by decide))
    (cmp_r8_imm8_effect_exact 0x100003c0b 0xfa 0xe5 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (octet s 2) ((0xe5 : BitVec 8)) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_7,f,Refine.cmpSpec_CF,cmpSpec_ZF,Refine.toNat_lt_or_beq]

theorem step3c0e [DataModel σ] (h : CertCursor callCode origin s 0x3c0e) :
    ∃ t, CertCursor callCode origin t (if cond s 7 then 0x3c20 else 0x3c10) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 7 then 0x3c20 else 0x3c10)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100003c0e)
      (jcc_rel8_effect_step 0x100003c0e 7 0x10) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100003c0e)
      (jcc_rel8_effect_exact 0x100003c0e 7 0x10) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 7 then pcAt 0x3c20 else pcAt 0x3c10) = _; cases cond s 7 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem step3c10 (h : CertCursor callCode origin s 0x3c10) :
    ∃ t, CertCursor callCode origin t 0x3c12 ∧
      gpr t = gpr s ∧
      cond t 4 = (octet s 0 == (0x5f : BitVec 8)) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3c12
    (cmp_al_imm8_effect_step 0x100003c10 0x5f)
    (cmp_al_imm8_effect_exact 0x100003c10 0x5f)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (octet s 0) ((0x5f : BitVec 8)) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF]

theorem step3c12 [DataModel σ] (h : CertCursor callCode origin s 0x3c12) :
    ∃ t, CertCursor callCode origin t (if cond s 4 then 0x3c20 else 0x3c14) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 4 then 0x3c20 else 0x3c14)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100003c12)
      (jcc_rel8_effect_step 0x100003c12 4 0xc) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100003c12)
      (jcc_rel8_effect_exact 0x100003c12 4 0xc) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x3c20 else pcAt 0x3c14) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem step3c14 (h : CertCursor callCode origin s 0x3c14) :
    ∃ t, CertCursor callCode origin t 0x3c17 ∧
      gpr t = setReg (gpr s) 0 (((octet s 0).setWidth 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3c17
    (movzx_r32_r8_effect_step 0x100003c14 0xc0 (by decide) (by decide))
    (movzx_r32_r8_effect_exact 0x100003c14 0xc0 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem step3c17 (h : CertCursor callCode origin s 0x3c17) :
    ∃ t, CertCursor callCode origin t 0x3c1a ∧
      gpr t = gpr s ∧
      cond t 5 = !(dword s 0 == (0x2d : BitVec 32)) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3c1a
    (cmp_r32_imm8_effect_step 0x100003c17 0xf8 0x2d (by decide) (by decide))
    (cmp_r32_imm8_effect_exact 0x100003c17 0xf8 0x2d (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 0) ((0x2d : BitVec 32)) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

theorem step3c1a [DataModel σ] (h : CertCursor callCode origin s 0x3c1a) :
    ∃ t, CertCursor callCode origin t (if cond s 5 then 0x3fa9 else 0x3c20) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 5 then 0x3fa9 else 0x3c20)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100003c1a)
      (jcc_rel32_effect_step 0x100003c1a 5 0x389) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100003c1a)
      (jcc_rel32_effect_exact 0x100003c1a 5 0x389) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0x3fa9 else pcAt 0x3c20) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem step3c20 [DataModel σ] (h : CertCursor callCode origin s 0x3c20) (rd : DataReadable s (gpr s 1 + 0) 1) :
    ∃ t, CertCursor callCode origin t 0x3c22 ∧
      gpr t = setReg (gpr s) 0 (mergeGPR 8 (memLoad s.external (gpr s 1 + 0) 8) (gpr s 0)) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3c22
    (mov_r8_m8_effect_step_data 0x100003c20 0 (by decide) (.base 1 .none) (by decide) (by decide) (by decide))
    (mov_r8_m8_effect_exact_data 0x100003c20 0 (by decide) (.base 1 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem step3c22 (h : CertCursor callCode origin s 0x3c22) :
    ∃ t, CertCursor callCode origin t 0x3c25 ∧
      gpr t = setReg (gpr s) 1 (gpr s 1 + 1) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3c25
    (inc_r64_effect_step 0x100003c22 0x48 0xc1 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x100003c22 0x48 0xc1 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl

theorem step3c25 (h : CertCursor callCode origin s 0x3c25) :
    ∃ t, CertCursor callCode origin t 0x3c27 ∧
      gpr t = gpr s ∧
      cond t 5 = !(octet s 0 == 0) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3c27
    (test_r8_r8_effect_step 0x100003c25 0xc0 (by decide) (by decide) (by decide))
    (test_r8_r8_effect_exact 0x100003c25 0xc0 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((octet s 0 &&& octet s 0) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_5,f,BitVec.and_self]

theorem step3c27 [DataModel σ] (h : CertCursor callCode origin s 0x3c27) :
    ∃ t, CertCursor callCode origin t (if cond s 5 then 0x3bfb else 0x3c29) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 5 then 0x3bfb else 0x3c29)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100003c27)
      (jcc_rel8_effect_step 0x100003c27 5 0xd2) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100003c27)
      (jcc_rel8_effect_exact 0x100003c27 5 0xd2) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0x3bfb else pcAt 0x3c29) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem step3c29 [DataModel σ] (h : CertCursor callCode origin s 0x3c29) (rd : DataReadable s (gpr s 5 + (-128#64)) 8) :
    ∃ t, CertCursor callCode origin t 0x3c2d ∧
      gpr t = setReg (gpr s) 7 (memLoad s.external (gpr s 5 + (-128#64)) 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3c2d
    (mov_r64_m64_effect_step_data 0x100003c29 0x48 (by decide) 7 (.base 5 (.d8 0x80)) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x100003c29 0x48 (by decide) 7 (.base 5 (.d8 0x80)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem step3c2d [DataModel σ] [StackModel σ] (h : Binary.Site callCode s 0x3c2d)
    (w : DataWritable s (pushAddr s) 8) : ∃ t, Pushed s t 0x45e6 (pcAt 0x3c32) ∧ CertStep s t :=
  Checked.direct h w 0x45e6 0x3c32 0x9b4 rfl rfl rfl rfl (by decide)

theorem step3c32 (h : CertCursor callCode origin s 0x3c32) :
    ∃ t, CertCursor callCode origin t 0x3c34 ∧
      gpr t = gpr s ∧
      cond t 4 = (dword s 0 == 0) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3c34
    (test_r32_r32_effect_step 0x100003c32 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x100003c32 0xc0 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((dword s 0 &&& dword s 0) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,f,BitVec.and_self]

theorem step3c34 [DataModel σ] (h : CertCursor callCode origin s 0x3c34) :
    ∃ t, CertCursor callCode origin t (if cond s 4 then 0x3fa9 else 0x3c3a) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 4 then 0x3fa9 else 0x3c3a)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100003c34)
      (jcc_rel32_effect_step 0x100003c34 4 0x36f) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100003c34)
      (jcc_rel32_effect_exact 0x100003c34 4 0x36f) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x3fa9 else pcAt 0x3c3a) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked.ProjectItem
