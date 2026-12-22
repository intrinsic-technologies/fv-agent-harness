import Harness.Proofs.HighResponseFrame
import Harness.Proofs.ProcessService.HighHistoryFrame

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

namespace JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked.MemberWalk
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open _root_.JobChannel.Harness
open Transport

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [Translate_Linear_To_Physical.Semantics σ] [Handle_Vectored_Event.Semantics σ]
    [MemoryModel σ] {s origin : X86.State σ}

theorem x31ef [DataModel σ] (h : Binary.Site memberCode s 0x31ef)
    (w : DataWritable s (gpr s 5 + (-56#64)) 8) :
    ∃ t, Checked.PutBlock s t 0x31f3 (gpr s 5 + (-56#64)) (gpr s 13) := by
  refine Checked.putBlock (n := 64) h 0x31f3 w (gpr s 13)
    (mov_m64_r64_effect_step_data 0x1000031ef 0x4c (by decide) 5 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x1000031ef 0x4c (by decide) 5 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM64R64Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM64R64Effect]) rfl)

theorem x31f3 [DataModel σ] (h : Binary.Site memberCode s 0x31f3)
    (w : DataWritable s (gpr s 5 + (-120#64)) 8) :
    ∃ t, Checked.PutBlock s t 0x31f7 (gpr s 5 + (-120#64)) (gpr s 1) := by
  refine Checked.putBlock (n := 64) h 0x31f7 w (gpr s 1)
    (mov_m64_r64_effect_step_data 0x1000031f3 0x48 (by decide) 1 (.base 5 (.d8 0x88)) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x1000031f3 0x48 (by decide) 1 (.base 5 (.d8 0x88)) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM64R64Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM64R64Effect]) rfl)

theorem x31f7 [DataModel σ] (h : Binary.Site memberCode s 0x31f7)
    (w : DataWritable s (gpr s 5 + (-104#64)) 8) :
    ∃ t, Checked.PutBlock s t 0x31fb (gpr s 5 + (-104#64)) (gpr s 11) := by
  refine Checked.putBlock (n := 64) h 0x31fb w (gpr s 11)
    (mov_m64_r64_effect_step_data 0x1000031f7 0x4c (by decide) 3 (.base 5 (.d8 0x98)) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x1000031f7 0x4c (by decide) 3 (.base 5 (.d8 0x98)) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM64R64Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM64R64Effect]) rfl)

theorem x31fb [DataModel σ] (h : Binary.Site memberCode s 0x31fb)
    (w : DataWritable s (gpr s 5 + (-112#64)) 8) :
    ∃ t, Checked.PutBlock s t 0x31ff (gpr s 5 + (-112#64)) (gpr s 14) := by
  refine Checked.putBlock (n := 64) h 0x31ff w (gpr s 14)
    (mov_m64_r64_effect_step_data 0x1000031fb 0x4c (by decide) 6 (.base 5 (.d8 0x90)) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x1000031fb 0x4c (by decide) 6 (.base 5 (.d8 0x90)) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM64R64Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM64R64Effect]) rfl)

theorem x31ff (h : CertCursor memberCode origin s 0x31ff) :
    ∃ t, CertCursor memberCode origin t 0x3203 ∧
      gpr t = setReg (gpr s) 7 ((gpr s 5 + (-96#64))) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3203
    (lea_r64_effect_step 0x1000031ff 0x48 (by decide) 7 (.base 5 (.d8 0xa0)) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x1000031ff 0x48 (by decide) 7 (.base 5 (.d8 0xa0)) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem x3203 (h : CertCursor memberCode origin s 0x3203) :
    ∃ t, CertCursor memberCode origin t 0x320a ∧
      gpr t = setReg (gpr s) 6 ((gpr s 5 + (-224#64))) := by
  obtain ⟨t,go,e⟩ := certExec h 0x320a
    (lea_r64_effect_step 0x100003203 0x48 (by decide) 6 (.base 5 (.d32 0xffffff20)) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100003203 0x48 (by decide) 6 (.base 5 (.d32 0xffffff20)) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem x320a (h : CertCursor memberCode origin s 0x320a) :
    ∃ t, CertCursor memberCode origin t 0x320d ∧
      gpr t = setReg (gpr s) 13 (gpr s 10) := by
  obtain ⟨t,go,e⟩ := certExec h 0x320d
    (mov_r64_r64_effect_step 0x10000320a 0x4d 0xd5 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x10000320a 0x4d 0xd5 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 13) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 13,.rip]; simp; exact ne) rfl

theorem x320d [DataModel σ] [StackModel σ] (h : Binary.Site memberCode s 0x320d)
    (w : DataWritable s (pushAddr s) 8) : ∃ t, Pushed s t 0x40a2 (pcAt 0x3212) ∧ CertStep s t :=
  Checked.direct h w 0x40a2 0x3212 0xe90 rfl rfl rfl rfl (by decide)

theorem x3212 (h : CertCursor memberCode origin s 0x3212) :
    ∃ t, CertCursor memberCode origin t 0x3214 ∧
      gpr t = gpr s ∧
      cond t 4 = (dword s 0 == 0) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3214
    (test_r32_r32_effect_step 0x100003212 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x100003212 0xc0 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((dword s 0 &&& dword s 0) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,f,BitVec.and_self]

theorem x3214 [DataModel σ] (h : CertCursor memberCode origin s 0x3214) :
    ∃ t, CertCursor memberCode origin t (if cond s 4 then 0x3fa6 else 0x321a) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 4 then 0x3fa6 else 0x321a)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100003214)
      (jcc_rel32_effect_step 0x100003214 4 0xd8c) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100003214)
      (jcc_rel32_effect_exact 0x100003214 4 0xd8c) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x3fa6 else pcAt 0x321a) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x321a (h : CertCursor memberCode origin s 0x321a) :
    ∃ t, CertCursor memberCode origin t 0x321d ∧
      gpr t = setReg (gpr s) 10 (gpr s 13) := by
  obtain ⟨t,go,e⟩ := certExec h 0x321d
    (mov_r64_r64_effect_step 0x10000321a 0x4d 0xea (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x10000321a 0x4d 0xea (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 10) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 10,.rip]; simp; exact ne) rfl

theorem x321d (h : CertCursor memberCode origin s 0x321d) :
    ∃ t, CertCursor memberCode origin t 0x3220 ∧
      gpr t = setReg (gpr s) 12 ((dword s 12 + 1).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3220
    (inc_r32_rex_effect_step 0x10000321d 0x41 0xc4 (by decide) (by decide) (by decide))
    (inc_r32_rex_effect_exact 0x10000321d 0x41 0xc4 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 12) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 12,.flags,.rip]; simp; exact ne) rfl

theorem x3220 [DataModel σ] (h : CertCursor memberCode origin s 0x3220) (rd : DataReadable s (gpr s 5 + (-224#64)) 4) :
    ∃ t, CertCursor memberCode origin t 0x3226 ∧
      gpr t = setReg (gpr s) 0 ((memLoad s.external (gpr s 5 + (-224#64)) 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3226
    (mov_r32_m32_low_effect_step_data 0x100003220 0 (.base 5 (.d32 0xffffff20)) (by decide) (by decide) (by decide))
    (mov_r32_m32_low_effect_exact_data 0x100003220 0 (.base 5 (.d32 0xffffff20)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem x3226 [DataModel σ] (h : Binary.Site memberCode s 0x3226)
    (w : DataWritable s (gpr s 5 + (-64#64)) 8) :
    ∃ t, Checked.PutBlock s t 0x322a (gpr s 5 + (-64#64)) (gpr s 0) := by
  refine Checked.putBlock (n := 64) h 0x322a w (gpr s 0)
    (mov_m64_r64_effect_step_data 0x100003226 0x48 (by decide) 0 (.base 5 (.d8 0xc0)) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x100003226 0x48 (by decide) 0 (.base 5 (.d8 0xc0)) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM64R64Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM64R64Effect]) rfl)

theorem x322a [DataModel σ] (h : CertCursor memberCode origin s 0x322a) (rd : DataReadable s (gpr s 5 + (-48#64)) 8) :
    ∃ t, CertCursor memberCode origin t 0x322e ∧
      gpr t = gpr s ∧
      cond t 6 = decide ((memLoad s.external (gpr s 5 + (-48#64)) 64).toNat ≤ (gpr s 12).toNat) := by
  obtain ⟨t,go,e⟩ := certExec h 0x322e
    (cmp_m64_r64_effect_step_data 0x10000322a 0x4c (by decide) 4 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))
    (cmp_m64_r64_effect_exact_data 0x10000322a 0x4c (by decide) 4 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (memLoad s.external (gpr s 5 + (-48#64)) 64) (gpr s 12) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_6,f,Refine.cmpSpec_CF,cmpSpec_ZF,Refine.toNat_lt_or_beq]

theorem x322e [DataModel σ] (h : CertCursor memberCode origin s 0x322e) :
    ∃ t, CertCursor memberCode origin t (if cond s 6 then 0x3282 else 0x3230) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 6 then 0x3282 else 0x3230)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000322e)
      (jcc_rel8_effect_step 0x10000322e 6 0x52) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000322e)
      (jcc_rel8_effect_exact 0x10000322e 6 0x52) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 6 then pcAt 0x3282 else pcAt 0x3230) = _; cases cond s 6 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x3230 (h : CertCursor memberCode origin s 0x3230) :
    ∃ t, CertCursor memberCode origin t 0x3237 ∧
      gpr t = setReg (gpr s) 0 (0x1009e7770) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3237
    (lea_r64_effect_step 0x100003230 0x48 (by decide) 0 (.rip 0x9e4539) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100003230 0x48 (by decide) 0 (.rip 0x9e4539) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem x3237 [DataModel σ] (h : CertCursor memberCode origin s 0x3237) (rd : DataReadable s (gpr s 5 + (-64#64)) 8) :
    ∃ t, CertCursor memberCode origin t 0x323b ∧
      gpr t = setReg (gpr s) 1 (memLoad s.external (gpr s 5 + (-64#64)) 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x323b
    (mov_r64_m64_effect_step_data 0x100003237 0x48 (by decide) 1 (.base 5 (.d8 0xc0)) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x100003237 0x48 (by decide) 1 (.base 5 (.d8 0xc0)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem x323b (h : CertCursor memberCode origin s 0x323b) :
    ∃ t, CertCursor memberCode origin t 0x323f ∧
      gpr t = setReg (gpr s) 15 ((gpr s 0 + (gpr s 1 <<< (0 : Nat)) + 0)) := by
  obtain ⟨t,go,e⟩ := certExec h 0x323f
    (lea_r64_effect_step 0x10000323b 0x4c (by decide) 7 (.sib 0 (some 1) 0 .none) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x10000323b 0x4c (by decide) 7 (.sib 0 (some 1) 0 .none) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 15) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 15,.rip]; simp; exact ne) rfl

theorem x323f (h : CertCursor memberCode origin s 0x323f) :
    ∃ t, CertCursor memberCode origin t 0x3245 ∧
      gpr t = setReg (gpr s) 14 (((0x80 : BitVec 32)).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3245
    (mov_r32_imm32_rex_effect_step 0x10000323f 0x41 0xbe (by decide) (by decide) 0x80)
    (mov_r32_imm32_rex_effect_exact 0x10000323f 0x41 0xbe (by decide) (by decide) 0x80)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 14) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 14,.rip]; simp; exact ne) rfl

theorem x3245 (h : CertCursor memberCode origin s 0x3245) :
    ∃ t, CertCursor memberCode origin t 0x3248 ∧
      gpr t = setReg (gpr s) 14 ((dword s 14 - 0x1).setWidth 64) ∧
      cond t 4 = ((dword s 14 - 0x1) == 0) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3248
    (dec_r32_rex_effect_step 0x100003245 0x41 0xce (by decide) (by decide) (by decide))
    (dec_r32_rex_effect_exact 0x100003245 0x41 0xce (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · refine written (t := t) (s := s) (d := 14) e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 14,.flags,.rip]; simp; exact ne) rfl
  · have f : (CoreTransfer.status t).ZF =
        ((dword s 14 - 0x1) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,f]

theorem x3248 [DataModel σ] (h : CertCursor memberCode origin s 0x3248) :
    ∃ t, CertCursor memberCode origin t (if cond s 4 then 0x3fa6 else 0x324e) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 4 then 0x3fa6 else 0x324e)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100003248)
      (jcc_rel32_effect_step 0x100003248 4 0xd58) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100003248)
      (jcc_rel32_effect_exact 0x100003248 4 0xd58) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x3fa6 else pcAt 0x324e) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x324e (h : CertCursor memberCode origin s 0x324e) :
    ∃ t, CertCursor memberCode origin t 0x3251 ∧
      gpr t = setReg (gpr s) 0 ((dword s 12).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3251
    (mov_r32_r32_rex_effect_step 0x10000324e 0x44 0xe0 (by decide) (by decide))
    (mov_r32_r32_rex_effect_exact 0x10000324e 0x44 0xe0 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem x3251 (h : CertCursor memberCode origin s 0x3251) :
    ∃ t, CertCursor memberCode origin t 0x3255 ∧
      gpr t = setReg (gpr s) 12 ((gpr s 0 + (gpr s 0 <<< (2 : Nat)) + 0)) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3255
    (lea_r64_effect_step 0x100003251 0x4c (by decide) 4 (.sib 0 (some 0) 2 .none) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100003251 0x4c (by decide) 4 (.sib 0 (some 0) 2 .none) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 12) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 12,.rip]; simp; exact ne) rfl

theorem x3255 [DataModel σ] (h : CertCursor memberCode origin s 0x3255) (rd : DataReadable s (gpr s 10 + (gpr s 12 <<< (2 : Nat)) + 0x8) 4) :
    ∃ t, CertCursor memberCode origin t 0x325a ∧
      gpr t = setReg (gpr s) 6 ((memLoad s.external (gpr s 10 + (gpr s 12 <<< (2 : Nat)) + 0x8) 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x325a
    (mov_r32_m32_effect_step_data 0x100003255 0x43 (by decide) 6 (.sib 10 (some 12) 2 (.d8 0x8)) (by decide) (by decide) (by decide))
    (mov_r32_m32_effect_exact_data 0x100003255 0x43 (by decide) 6 (.sib 10 (some 12) 2 (.d8 0x8)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem x325a (h : CertCursor memberCode origin s 0x325a) :
    ∃ t, CertCursor memberCode origin t 0x3261 ∧
      gpr t = setReg (gpr s) 0 (0x1009e7770) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3261
    (lea_r64_effect_step 0x10000325a 0x48 (by decide) 0 (.rip 0x9e450f) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x10000325a 0x48 (by decide) 0 (.rip 0x9e450f) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem x3261 (h : CertCursor memberCode origin s 0x3261) :
    ∃ t, CertCursor memberCode origin t 0x3264 ∧
      gpr t = setReg (gpr s) 6 (gpr s 6 + gpr s 0) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3264
    (add_r64_r64_effect_step 0x100003261 0x48 0xc6 (by decide) (by decide))
    (add_r64_r64_effect_exact 0x100003261 0x48 0xc6 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.flags,.rip]; simp; exact ne) rfl

theorem x3264 (h : CertCursor memberCode origin s 0x3264) :
    ∃ t, CertCursor memberCode origin t 0x3267 ∧
      gpr t = setReg (gpr s) 7 (gpr s 15) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3267
    (mov_r64_r64_effect_step 0x100003264 0x4c 0xff (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100003264 0x4c 0xff (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem x3267 [DataModel σ] [StackModel σ] (h : Binary.Site memberCode s 0x3267)
    (w : DataWritable s (pushAddr s) 8) : ∃ t, Pushed s t 0xe0 (pcAt 0x326c) ∧ CertStep s t :=
  Checked.direct h w 0xe0 0x326c 0xffffce74 rfl rfl rfl rfl (by decide)

theorem x326c (h : CertCursor memberCode origin s 0x326c) :
    ∃ t, CertCursor memberCode origin t 0x326e ∧
      gpr t = gpr s ∧
      cond t 4 = (dword s 0 == 0) := by
  obtain ⟨t,go,e⟩ := certExec h 0x326e
    (test_r32_r32_effect_step 0x10000326c 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x10000326c 0xc0 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((dword s 0 &&& dword s 0) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,f,BitVec.and_self]

theorem x326e [DataModel σ] (h : CertCursor memberCode origin s 0x326e) :
    ∃ t, CertCursor memberCode origin t (if cond s 4 then 0x3fa6 else 0x3274) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 4 then 0x3fa6 else 0x3274)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000326e)
      (jcc_rel32_effect_step 0x10000326e 4 0xd32) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000326e)
      (jcc_rel32_effect_exact 0x10000326e 4 0xd32) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x3fa6 else pcAt 0x3274) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x3274 (h : CertCursor memberCode origin s 0x3274) :
    ∃ t, CertCursor memberCode origin t 0x3277 ∧
      gpr t = setReg (gpr s) 10 (gpr s 13) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3277
    (mov_r64_r64_effect_step 0x100003274 0x4d 0xea (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100003274 0x4d 0xea (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 10) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 10,.rip]; simp; exact ne) rfl

theorem x3277 [DataModel σ] (h : CertCursor memberCode origin s 0x3277) (rd : DataReadable s (gpr s 13 + (gpr s 12 <<< (2 : Nat)) + 0x4) 4) :
    ∃ t, CertCursor memberCode origin t 0x327c ∧
      gpr t = setReg (gpr s) 12 ((memLoad s.external (gpr s 13 + (gpr s 12 <<< (2 : Nat)) + 0x4) 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x327c
    (mov_r32_m32_effect_step_data 0x100003277 0x47 (by decide) 4 (.sib 13 (some 12) 2 (.d8 0x4)) (by decide) (by decide) (by decide))
    (mov_r32_m32_effect_exact_data 0x100003277 0x47 (by decide) 4 (.sib 13 (some 12) 2 (.d8 0x4)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 12) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 12,.rip]; simp; exact ne) rfl

theorem x327c [DataModel σ] (h : CertCursor memberCode origin s 0x327c) (rd : DataReadable s (gpr s 5 + (-48#64)) 4) :
    ∃ t, CertCursor memberCode origin t 0x3280 ∧
      gpr t = gpr s ∧
      cond t 2 = decide ((dword s 12).toNat < (memLoad s.external (gpr s 5 + (-48#64)) 32).toNat) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3280
    (cmp_r32_m32_rex_effect_step_data 0x10000327c 0x44 (by decide) 4 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))
    (cmp_r32_m32_rex_effect_exact_data 0x10000327c 0x44 (by decide) 4 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 12) (memLoad s.external (gpr s 5 + (-48#64)) 32) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_2,f,Refine.cmpSpec_CF]

theorem x3280 [DataModel σ] (h : CertCursor memberCode origin s 0x3280) :
    ∃ t, CertCursor memberCode origin t (if cond s 2 then 0x3245 else 0x3282) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 2 then 0x3245 else 0x3282)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100003280)
      (jcc_rel8_effect_step 0x100003280 2 0xc3) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100003280)
      (jcc_rel8_effect_exact 0x100003280 2 0xc3) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 2 then pcAt 0x3245 else pcAt 0x3282) = _; cases cond s 2 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked.MemberWalk
