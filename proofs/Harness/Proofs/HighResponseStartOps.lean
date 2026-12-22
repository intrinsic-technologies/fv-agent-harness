import Harness.Proofs.HighResponseFrame
import Harness.Proofs.ProcessService.HighHistoryFrame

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

variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u origin : X86.State σ}

theorem x3041 (h : CertCursor entryCode origin s 0x3041) :
    ∃ t, CertCursor entryCode origin t 0x3044 ∧
      gpr t = setReg (gpr s) 5 (gpr s 4) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3044
    (mov_r64_r64_effect_step 0x100003041 0x48 0xe5 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100003041 0x48 0xe5 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 5) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 5,.rip]; simp; exact ne) rfl

theorem x304d (h : CertCursor entryCode origin s 0x304d) :
    ∃ t, CertCursor entryCode origin t 0x3054 ∧
      gpr t = setReg (gpr s) 4 (gpr s 4 - 0x1b8) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3054
    (sub_r64_imm32_effect_step 0x10000304d 0x48 0xec 0x1b8 (by decide) (by decide) (by decide))
    (sub_r64_imm32_effect_exact 0x10000304d 0x48 0xec 0x1b8 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 4) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 4,.flags,.rip]; simp; exact ne) rfl

theorem x3054 (h : CertCursor entryCode origin s 0x3054) :
    ∃ t, CertCursor entryCode origin t 0x3056 ∧
      gpr t = setReg (gpr s) 3 ((dword s 6).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3056
    (mov_r32_r32_effect_step 0x100003054 0xf3 (by decide))
    (mov_r32_r32_effect_exact 0x100003054 0xf3 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 3) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 3,.rip]; simp; exact ne) rfl

theorem x3056 (h : CertCursor entryCode origin s 0x3056) :
    ∃ t, CertCursor entryCode origin t 0x3059 ∧
      gpr t = setReg (gpr s) 15 ((dword s 15 ^^^ dword s 15).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3059
    (xor_r32_r32_rex_effect_step 0x100003056 0x45 0xff (by decide) (by decide))
    (xor_r32_r32_rex_effect_exact 0x100003056 0x45 0xff (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 15) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 15,.flags,.rip]; simp; exact ne) rfl

theorem x3059 [DataModel σ] (h : Binary.Site entryCode s 0x3059)
    (w : DataWritable s 0x1008a7744 4) :
    ∃ t, Checked.PutBlock s t 0x3060 0x1008a7744 (dword s 15) := by
  refine Checked.putBlock (n := 32) h 0x3060 w (dword s 15)
    (mov_m32_r32_effect_step_data 0x100003059 0x44 (by decide) 7 (.rip 0x8a46e4) (by decide) (by decide) (by decide))
    (mov_m32_r32_effect_exact_data 0x100003059 0x44 (by decide) 7 (.rip 0x8a46e4) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM32R32Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM32R32Effect]) rfl)

theorem x3060 [DataModel σ] (h : Binary.Site entryCode s 0x3060)
    (w : DataWritable s 0x1008a7748 4) :
    ∃ t, Checked.PutBlock s t 0x3067 0x1008a7748 (dword s 15) := by
  refine Checked.putBlock (n := 32) h 0x3067 w (dword s 15)
    (mov_m32_r32_effect_step_data 0x100003060 0x44 (by decide) 7 (.rip 0x8a46e1) (by decide) (by decide) (by decide))
    (mov_m32_r32_effect_exact_data 0x100003060 0x44 (by decide) 7 (.rip 0x8a46e1) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM32R32Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM32R32Effect]) rfl)

theorem x3067 (h : CertCursor entryCode origin s 0x3067) :
    ∃ t, CertCursor entryCode origin t 0x306a ∧
      gpr t = setReg (gpr s) 0 (((gpr s 3 + (-1#64)).setWidth 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x306a
    (lea_r32_effect_step 0x100003067 0 (.base 3 (.d8 0xff)) (by decide) (by decide) (by decide))
    (lea_r32_effect_exact 0x100003067 0 (.base 3 (.d8 0xff)) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem x306a (h : CertCursor entryCode origin s 0x306a) :
    ∃ t, CertCursor entryCode origin t 0x306f ∧
      gpr t = gpr s ∧
      cond t 7 = !decide ((dword s 0).toNat ≤ ((0x3fffff : BitVec 32)).toNat) := by
  obtain ⟨t,go,e⟩ := certExec h 0x306f
    (cmp_eax_imm32_effect_step 0x10000306a 0x3fffff)
    (cmp_eax_imm32_effect_exact 0x10000306a 0x3fffff)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 0) ((0x3fffff : BitVec 32)) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_7,f,Refine.cmpSpec_CF,cmpSpec_ZF,Refine.toNat_lt_or_beq]

theorem x306f [DataModel σ] (h : CertCursor entryCode origin s 0x306f) :
    ∃ t, CertCursor entryCode origin t (if cond s 7 then 0x3fa9 else 0x3075) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 7 then 0x3fa9 else 0x3075)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000306f)
      (jcc_rel32_effect_step 0x10000306f 7 0xf34) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000306f)
      (jcc_rel32_effect_exact 0x10000306f 7 0xf34) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 7 then pcAt 0x3fa9 else pcAt 0x3075) = _; cases cond s 7 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x3075 (h : CertCursor entryCode origin s 0x3075) :
    ∃ t, CertCursor entryCode origin t 0x3078 ∧
      gpr t = setReg (gpr s) 14 (gpr s 7) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3078
    (mov_r64_r64_effect_step 0x100003075 0x49 0xfe (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100003075 0x49 0xfe (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 14) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 14,.rip]; simp; exact ne) rfl

theorem x3078 (h : CertCursor entryCode origin s 0x3078) :
    ∃ t, CertCursor entryCode origin t 0x307b ∧
      gpr t = gpr s ∧
      cond t 4 = (gpr s 7 == 0) := by
  obtain ⟨t,go,e⟩ := certExec h 0x307b
    (test_r64_r64_effect_step 0x100003078 0x48 0xff (by decide) (by decide))
    (test_r64_r64_effect_exact 0x100003078 0x48 0xff (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((gpr s 7 &&& gpr s 7) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,f,BitVec.and_self]

theorem x307b [DataModel σ] (h : CertCursor entryCode origin s 0x307b) :
    ∃ t, CertCursor entryCode origin t (if cond s 4 then 0x3fa9 else 0x3081) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 4 then 0x3fa9 else 0x3081)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000307b)
      (jcc_rel32_effect_step 0x10000307b 4 0xf28) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000307b)
      (jcc_rel32_effect_exact 0x10000307b 4 0xf28) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x3fa9 else pcAt 0x3081) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x3081 (h : CertCursor entryCode origin s 0x3081) :
    ∃ t, CertCursor entryCode origin t 0x3084 ∧
      gpr t = setReg (gpr s) 13 (gpr s 2) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3084
    (mov_r64_r64_effect_step 0x100003081 0x49 0xd5 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100003081 0x49 0xd5 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 13) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 13,.rip]; simp; exact ne) rfl

theorem x3084 (h : CertCursor entryCode origin s 0x3084) :
    ∃ t, CertCursor entryCode origin t 0x3087 ∧
      gpr t = gpr s ∧
      cond t 4 = (gpr s 2 == 0) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3087
    (test_r64_r64_effect_step 0x100003084 0x48 0xd2 (by decide) (by decide))
    (test_r64_r64_effect_exact 0x100003084 0x48 0xd2 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((gpr s 2 &&& gpr s 2) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,f,BitVec.and_self]

theorem x3087 [DataModel σ] (h : CertCursor entryCode origin s 0x3087) :
    ∃ t, CertCursor entryCode origin t (if cond s 4 then 0x3fa9 else 0x308d) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 4 then 0x3fa9 else 0x308d)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100003087)
      (jcc_rel32_effect_step 0x100003087 4 0xf1c) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100003087)
      (jcc_rel32_effect_exact 0x100003087 4 0xf1c) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x3fa9 else pcAt 0x308d) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x308d (h : CertCursor entryCode origin s 0x308d) :
    ∃ t, CertCursor entryCode origin t 0x3090 ∧
      gpr t = gpr s ∧
      cond t 4 = (gpr s 1 == 0) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3090
    (test_r64_r64_effect_step 0x10000308d 0x48 0xc9 (by decide) (by decide))
    (test_r64_r64_effect_exact 0x10000308d 0x48 0xc9 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((gpr s 1 &&& gpr s 1) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,f,BitVec.and_self]

theorem x3090 [DataModel σ] (h : CertCursor entryCode origin s 0x3090) :
    ∃ t, CertCursor entryCode origin t (if cond s 4 then 0x3fa9 else 0x3096) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 4 then 0x3fa9 else 0x3096)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100003090)
      (jcc_rel32_effect_step 0x100003090 4 0xf13) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100003090)
      (jcc_rel32_effect_exact 0x100003090 4 0xf13) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x3fa9 else pcAt 0x3096) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

open ToolsArgs (ReturnLayout SavedLayout slotSP savedIndex)
variable {after : σ} {verdict : Word} [DataModel σ]

theorem entrySave [StackModel σ] (layout : SavedLayout entryCode s) (start : Binary.Site entryCode s 0x3040) :
    ∃ t, Saving entryCode s t 0x304d 6 ∧ gpr t 5 = slotSP s 1 := by
  have p : Saving entryCode s s 0x3040 0 := Saving.start start
  obtain ⟨a,pa,_⟩ := Saving.pushSlot layout p (by decide) rfl 0x3041 1
    (push_r64_effect_step_data 0x100003040 0x55 (by decide))
    (push_r64_effect_exact_data 0x100003040 0x55 (by decide)) rfl rfl rfl
  obtain ⟨b,pb,gb⟩ := x3041 (CertCursor.start pa.toSite)
  have p1 := pa.setBP pb gb
  obtain ⟨t2,p2,bp2⟩ := Saving.pushSlot layout p1 (by decide)
    (p1.keep _ (by decide) (by decide)) 0x3046 2
    (push_r64_rex_effect_step_data 0x100003044 0x41 0x57 (by decide) (by decide))
    (push_r64_rex_effect_exact_data 0x100003044 0x41 0x57 (by decide) (by decide)) rfl rfl rfl
  obtain ⟨t3,p3,bp3⟩ := Saving.pushSlot layout p2 (by decide)
    (p2.keep _ (by decide) (by decide)) 0x3048 2
    (push_r64_rex_effect_step_data 0x100003046 0x41 0x56 (by decide) (by decide))
    (push_r64_rex_effect_exact_data 0x100003046 0x41 0x56 (by decide) (by decide)) rfl rfl rfl
  obtain ⟨t4,p4,bp4⟩ := Saving.pushSlot layout p3 (by decide)
    (p3.keep _ (by decide) (by decide)) 0x304a 2
    (push_r64_rex_effect_step_data 0x100003048 0x41 0x55 (by decide) (by decide))
    (push_r64_rex_effect_exact_data 0x100003048 0x41 0x55 (by decide) (by decide)) rfl rfl rfl
  obtain ⟨t5,p5,bp5⟩ := Saving.pushSlot layout p4 (by decide)
    (p4.keep _ (by decide) (by decide)) 0x304c 2
    (push_r64_rex_effect_step_data 0x10000304a 0x41 0x54 (by decide) (by decide))
    (push_r64_rex_effect_exact_data 0x10000304a 0x41 0x54 (by decide) (by decide)) rfl rfl rfl
  obtain ⟨t6,p6,bp6⟩ := Saving.pushSlot layout p5 (by decide)
    (p5.keep _ (by decide) (by decide)) 0x304d 1
    (push_r64_effect_step_data 0x10000304c 0x53 (by decide))
    (push_r64_effect_exact_data 0x10000304c 0x53 (by decide)) rfl rfl rfl
  refine ⟨t6,p6,?_⟩
  rw [bp6,bp5,bp4,bp3,bp2,gb]; exact pa.sp

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked
