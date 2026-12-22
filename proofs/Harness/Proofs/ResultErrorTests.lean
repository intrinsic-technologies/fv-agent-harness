import Harness.Proofs.ResultErrorCode

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2500000

namespace JobChannel.HTTPS.Agent.ProcessResults.Err
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared
open _root_.JobChannel.Harness (literal)
open Harness.Spec.Headline

variable {s t origin : CPU}

theorem test15b4 (h : ToolsTrace.Cursor nameCode origin s 0x15b4) :
    ∃ t, ToolsTrace.Cursor nameCode origin t
      (if (gpr s 7).toInt ≤ -15 then 0x15f1 else 0x15ba) ∧ gpr t = gpr s := by
  obtain ⟨a,pa,e⟩ := ToolsTrace.exec h 0x15b8
    (cmp_r64_imm8_effect_step 0x1000015b4 0x48 0xff 0xf1 (by decide) (by decide) (by decide))
    (cmp_r64_imm8_effect_exact 0x1000015b4 0x48 0xff 0xf1 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  have f : CoreTransfer.status a = cmpSpec (gpr s 7) 0xfffffffffffffff1 := sameFlags e.flags
  obtain ⟨t,pt,w⟩ := ToolsTrace.exec pa (if cond a 14 then 0x15f1 else 0x15ba)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000015b8)
      (jcc_rel8_effect_step 0x1000015b8 14 0x37)
      (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000015b8)
      (jcc_rel8_effect_exact 0x1000015b8 14 0x37)
      (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    pa.rip rfl rfl rfl (by
      change (if cond a 14 then pcAt 0x15f1 else pcAt 0x15ba) = _
      cases cond a 14 <;> rfl)
  have dest : (if cond a 14 then 0x15f1 else 0x15ba) =
      (if (gpr s 7).toInt ≤ -15 then 0x15f1 else 0x15ba) := by
    rw [CoreTransfer.cond,condHolds_14,f,cmpSpec_ZF,Refine.cmpSpec_lt,Refine.beq_or_toInt_lt]
    simp only [decide_eq_true_eq,
      show (0xfffffffffffffff1 : Word).toInt = -15 from rfl]
  rw [dest] at pt
  refine ⟨t,pt,funext fun x => Eq.trans (b := gpr a x) ?_ ?_⟩
  · exact w.agrees.agree (.reg x) (by change _ ∉ [Component.rip]; simp) rfl
  · exact e.agrees.agree (.reg x) (by change _ ∉ [Component.flags,.rip]; simp) rfl

theorem test15ba (h : ToolsTrace.Cursor nameCode origin s 0x15ba) :
    ∃ t, ToolsTrace.Cursor nameCode origin t
      (if (gpr s 7).toInt ≤ -10 then 0x15c0 else 0x1628) ∧ gpr t = gpr s := by
  obtain ⟨a,pa,e⟩ := ToolsTrace.exec h 0x15be
    (cmp_r64_imm8_effect_step 0x1000015ba 0x48 0xff 0xf6 (by decide) (by decide) (by decide))
    (cmp_r64_imm8_effect_exact 0x1000015ba 0x48 0xff 0xf6 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  have f : CoreTransfer.status a = cmpSpec (gpr s 7) 0xfffffffffffffff6 := sameFlags e.flags
  obtain ⟨t,pt,w⟩ := ToolsTrace.exec pa (if cond a 15 then 0x1628 else 0x15c0)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000015be)
      (jcc_rel8_effect_step 0x1000015be 15 0x68)
      (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000015be)
      (jcc_rel8_effect_exact 0x1000015be 15 0x68)
      (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    pa.rip rfl rfl rfl (by
      change (if cond a 15 then pcAt 0x1628 else pcAt 0x15c0) = _
      cases cond a 15 <;> rfl)
  have dest : (if cond a 15 then 0x1628 else 0x15c0) =
      (if (gpr s 7).toInt ≤ -10 then 0x15c0 else 0x1628) := by
    rw [CoreTransfer.cond,condHolds_15,f,cmpSpec_ZF,Refine.cmpSpec_lt,Refine.beq_or_toInt_lt]
    simp only [Bool.not_eq_true',decide_eq_false_iff_not,ite_not,
      show (0xfffffffffffffff6 : Word).toInt = -10 from rfl]
  rw [dest] at pt
  refine ⟨t,pt,funext fun x => Eq.trans (b := gpr a x) ?_ ?_⟩
  · exact w.agrees.agree (.reg x) (by change _ ∉ [Component.rip]; simp) rfl
  · exact e.agrees.agree (.reg x) (by change _ ∉ [Component.flags,.rip]; simp) rfl

theorem test15c0 (h : ToolsTrace.Cursor nameCode origin s 0x15c0) :
    ∃ t, ToolsTrace.Cursor nameCode origin t
      (if (gpr s 7).toInt ≤ -13 then 0x16aa else 0x15ca) ∧ gpr t = gpr s := by
  obtain ⟨a,pa,e⟩ := ToolsTrace.exec h 0x15c4
    (cmp_r64_imm8_effect_step 0x1000015c0 0x48 0xff 0xf3 (by decide) (by decide) (by decide))
    (cmp_r64_imm8_effect_exact 0x1000015c0 0x48 0xff 0xf3 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  have f : CoreTransfer.status a = cmpSpec (gpr s 7) 0xfffffffffffffff3 := sameFlags e.flags
  obtain ⟨t,pt,w⟩ := ToolsTrace.exec pa (if cond a 14 then 0x16aa else 0x15ca)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000015c4)
      (jcc_rel32_effect_step 0x1000015c4 14 0xe0)
      (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000015c4)
      (jcc_rel32_effect_exact 0x1000015c4 14 0xe0)
      (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    pa.rip rfl rfl rfl (by
      change (if cond a 14 then pcAt 0x16aa else pcAt 0x15ca) = _
      cases cond a 14 <;> rfl)
  have dest : (if cond a 14 then 0x16aa else 0x15ca) =
      (if (gpr s 7).toInt ≤ -13 then 0x16aa else 0x15ca) := by
    rw [CoreTransfer.cond,condHolds_14,f,cmpSpec_ZF,Refine.cmpSpec_lt,Refine.beq_or_toInt_lt]
    simp only [decide_eq_true_eq,
      show (0xfffffffffffffff3 : Word).toInt = -13 from rfl]
  rw [dest] at pt
  refine ⟨t,pt,funext fun x => Eq.trans (b := gpr a x) ?_ ?_⟩
  · exact w.agrees.agree (.reg x) (by change _ ∉ [Component.rip]; simp) rfl
  · exact e.agrees.agree (.reg x) (by change _ ∉ [Component.flags,.rip]; simp) rfl

theorem test15ca (h : ToolsTrace.Cursor nameCode origin s 0x15ca) :
    ∃ t, ToolsTrace.Cursor nameCode origin t
      (if (gpr s 7).toInt = -12 then 0x1717 else 0x15d4) ∧ gpr t = gpr s := by
  obtain ⟨a,pa,e⟩ := ToolsTrace.exec h 0x15ce
    (cmp_r64_imm8_effect_step 0x1000015ca 0x48 0xff 0xf4 (by decide) (by decide) (by decide))
    (cmp_r64_imm8_effect_exact 0x1000015ca 0x48 0xff 0xf4 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  have f : CoreTransfer.status a = cmpSpec (gpr s 7) 0xfffffffffffffff4 := sameFlags e.flags
  obtain ⟨t,pt,w⟩ := ToolsTrace.exec pa (if cond a 4 then 0x1717 else 0x15d4)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000015ce)
      (jcc_rel32_effect_step 0x1000015ce 4 0x143)
      (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000015ce)
      (jcc_rel32_effect_exact 0x1000015ce 4 0x143)
      (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    pa.rip rfl rfl rfl (by
      change (if cond a 4 then pcAt 0x1717 else pcAt 0x15d4) = _
      cases cond a 4 <;> rfl)
  have dest : (if cond a 4 then 0x1717 else 0x15d4) =
      (if (gpr s 7).toInt = -12 then 0x1717 else 0x15d4) := by
    rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF]
    simp only [beq_iff_eq,← BitVec.toInt_inj,
      show (0xfffffffffffffff4 : Word).toInt = -12 from rfl]
  rw [dest] at pt
  refine ⟨t,pt,funext fun x => Eq.trans (b := gpr a x) ?_ ?_⟩
  · exact w.agrees.agree (.reg x) (by change _ ∉ [Component.rip]; simp) rfl
  · exact e.agrees.agree (.reg x) (by change _ ∉ [Component.flags,.rip]; simp) rfl

theorem test15d4 (h : ToolsTrace.Cursor nameCode origin s 0x15d4) :
    ∃ t, ToolsTrace.Cursor nameCode origin t
      (if (gpr s 7).toInt = -11 then 0x16fc else 0x15de) ∧ gpr t = gpr s := by
  obtain ⟨a,pa,e⟩ := ToolsTrace.exec h 0x15d8
    (cmp_r64_imm8_effect_step 0x1000015d4 0x48 0xff 0xf5 (by decide) (by decide) (by decide))
    (cmp_r64_imm8_effect_exact 0x1000015d4 0x48 0xff 0xf5 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  have f : CoreTransfer.status a = cmpSpec (gpr s 7) 0xfffffffffffffff5 := sameFlags e.flags
  obtain ⟨t,pt,w⟩ := ToolsTrace.exec pa (if cond a 4 then 0x16fc else 0x15de)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000015d8)
      (jcc_rel32_effect_step 0x1000015d8 4 0x11e)
      (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000015d8)
      (jcc_rel32_effect_exact 0x1000015d8 4 0x11e)
      (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    pa.rip rfl rfl rfl (by
      change (if cond a 4 then pcAt 0x16fc else pcAt 0x15de) = _
      cases cond a 4 <;> rfl)
  have dest : (if cond a 4 then 0x16fc else 0x15de) =
      (if (gpr s 7).toInt = -11 then 0x16fc else 0x15de) := by
    rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF]
    simp only [beq_iff_eq,← BitVec.toInt_inj,
      show (0xfffffffffffffff5 : Word).toInt = -11 from rfl]
  rw [dest] at pt
  refine ⟨t,pt,funext fun x => Eq.trans (b := gpr a x) ?_ ?_⟩
  · exact w.agrees.agree (.reg x) (by change _ ∉ [Component.rip]; simp) rfl
  · exact e.agrees.agree (.reg x) (by change _ ∉ [Component.flags,.rip]; simp) rfl

theorem test15de (h : ToolsTrace.Cursor nameCode origin s 0x15de) :
    ∃ t, ToolsTrace.Cursor nameCode origin t
      (if (gpr s 7).toInt = -10 then 0x15e8 else 0x173b) ∧ gpr t = gpr s := by
  obtain ⟨a,pa,e⟩ := ToolsTrace.exec h 0x15e2
    (cmp_r64_imm8_effect_step 0x1000015de 0x48 0xff 0xf6 (by decide) (by decide) (by decide))
    (cmp_r64_imm8_effect_exact 0x1000015de 0x48 0xff 0xf6 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  have f : CoreTransfer.status a = cmpSpec (gpr s 7) 0xfffffffffffffff6 := sameFlags e.flags
  obtain ⟨t,pt,w⟩ := ToolsTrace.exec pa (if cond a 5 then 0x173b else 0x15e8)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000015e2)
      (jcc_rel32_effect_step 0x1000015e2 5 0x153)
      (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000015e2)
      (jcc_rel32_effect_exact 0x1000015e2 5 0x153)
      (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    pa.rip rfl rfl rfl (by
      change (if cond a 5 then pcAt 0x173b else pcAt 0x15e8) = _
      cases cond a 5 <;> rfl)
  have dest : (if cond a 5 then 0x173b else 0x15e8) =
      (if (gpr s 7).toInt = -10 then 0x15e8 else 0x173b) := by
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]
    simp only [Bool.not_eq_true',beq_eq_false_iff_ne,ne_eq,ite_not,← BitVec.toInt_inj,
      show (0xfffffffffffffff6 : Word).toInt = -10 from rfl]
  rw [dest] at pt
  refine ⟨t,pt,funext fun x => Eq.trans (b := gpr a x) ?_ ?_⟩
  · exact w.agrees.agree (.reg x) (by change _ ∉ [Component.rip]; simp) rfl
  · exact e.agrees.agree (.reg x) (by change _ ∉ [Component.flags,.rip]; simp) rfl

theorem test15f1 (h : ToolsTrace.Cursor nameCode origin s 0x15f1) :
    ∃ t, ToolsTrace.Cursor nameCode origin t
      (if (gpr s 7).toInt ≤ -25 then 0x1659 else 0x15f7) ∧ gpr t = gpr s := by
  obtain ⟨a,pa,e⟩ := ToolsTrace.exec h 0x15f5
    (cmp_r64_imm8_effect_step 0x1000015f1 0x48 0xff 0xe7 (by decide) (by decide) (by decide))
    (cmp_r64_imm8_effect_exact 0x1000015f1 0x48 0xff 0xe7 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  have f : CoreTransfer.status a = cmpSpec (gpr s 7) 0xffffffffffffffe7 := sameFlags e.flags
  obtain ⟨t,pt,w⟩ := ToolsTrace.exec pa (if cond a 14 then 0x1659 else 0x15f7)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000015f5)
      (jcc_rel8_effect_step 0x1000015f5 14 0x62)
      (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000015f5)
      (jcc_rel8_effect_exact 0x1000015f5 14 0x62)
      (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    pa.rip rfl rfl rfl (by
      change (if cond a 14 then pcAt 0x1659 else pcAt 0x15f7) = _
      cases cond a 14 <;> rfl)
  have dest : (if cond a 14 then 0x1659 else 0x15f7) =
      (if (gpr s 7).toInt ≤ -25 then 0x1659 else 0x15f7) := by
    rw [CoreTransfer.cond,condHolds_14,f,cmpSpec_ZF,Refine.cmpSpec_lt,Refine.beq_or_toInt_lt]
    simp only [decide_eq_true_eq,
      show (0xffffffffffffffe7 : Word).toInt = -25 from rfl]
  rw [dest] at pt
  refine ⟨t,pt,funext fun x => Eq.trans (b := gpr a x) ?_ ?_⟩
  · exact w.agrees.agree (.reg x) (by change _ ∉ [Component.rip]; simp) rfl
  · exact e.agrees.agree (.reg x) (by change _ ∉ [Component.flags,.rip]; simp) rfl

theorem test15f7 (h : ToolsTrace.Cursor nameCode origin s 0x15f7) :
    ∃ t, ToolsTrace.Cursor nameCode origin t
      (if (gpr s 7).toInt ≤ -22 then 0x1691 else 0x1601) ∧ gpr t = gpr s := by
  obtain ⟨a,pa,e⟩ := ToolsTrace.exec h 0x15fb
    (cmp_r64_imm8_effect_step 0x1000015f7 0x48 0xff 0xea (by decide) (by decide) (by decide))
    (cmp_r64_imm8_effect_exact 0x1000015f7 0x48 0xff 0xea (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  have f : CoreTransfer.status a = cmpSpec (gpr s 7) 0xffffffffffffffea := sameFlags e.flags
  obtain ⟨t,pt,w⟩ := ToolsTrace.exec pa (if cond a 14 then 0x1691 else 0x1601)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000015fb)
      (jcc_rel32_effect_step 0x1000015fb 14 0x90)
      (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000015fb)
      (jcc_rel32_effect_exact 0x1000015fb 14 0x90)
      (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    pa.rip rfl rfl rfl (by
      change (if cond a 14 then pcAt 0x1691 else pcAt 0x1601) = _
      cases cond a 14 <;> rfl)
  have dest : (if cond a 14 then 0x1691 else 0x1601) =
      (if (gpr s 7).toInt ≤ -22 then 0x1691 else 0x1601) := by
    rw [CoreTransfer.cond,condHolds_14,f,cmpSpec_ZF,Refine.cmpSpec_lt,Refine.beq_or_toInt_lt]
    simp only [decide_eq_true_eq,
      show (0xffffffffffffffea : Word).toInt = -22 from rfl]
  rw [dest] at pt
  refine ⟨t,pt,funext fun x => Eq.trans (b := gpr a x) ?_ ?_⟩
  · exact w.agrees.agree (.reg x) (by change _ ∉ [Component.rip]; simp) rfl
  · exact e.agrees.agree (.reg x) (by change _ ∉ [Component.flags,.rip]; simp) rfl

theorem test1601 (h : ToolsTrace.Cursor nameCode origin s 0x1601) :
    ∃ t, ToolsTrace.Cursor nameCode origin t
      (if (gpr s 7).toInt = -21 then 0x16f3 else 0x160b) ∧ gpr t = gpr s := by
  obtain ⟨a,pa,e⟩ := ToolsTrace.exec h 0x1605
    (cmp_r64_imm8_effect_step 0x100001601 0x48 0xff 0xeb (by decide) (by decide) (by decide))
    (cmp_r64_imm8_effect_exact 0x100001601 0x48 0xff 0xeb (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  have f : CoreTransfer.status a = cmpSpec (gpr s 7) 0xffffffffffffffeb := sameFlags e.flags
  obtain ⟨t,pt,w⟩ := ToolsTrace.exec pa (if cond a 4 then 0x16f3 else 0x160b)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001605)
      (jcc_rel32_effect_step 0x100001605 4 0xe8)
      (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001605)
      (jcc_rel32_effect_exact 0x100001605 4 0xe8)
      (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    pa.rip rfl rfl rfl (by
      change (if cond a 4 then pcAt 0x16f3 else pcAt 0x160b) = _
      cases cond a 4 <;> rfl)
  have dest : (if cond a 4 then 0x16f3 else 0x160b) =
      (if (gpr s 7).toInt = -21 then 0x16f3 else 0x160b) := by
    rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF]
    simp only [beq_iff_eq,← BitVec.toInt_inj,
      show (0xffffffffffffffeb : Word).toInt = -21 from rfl]
  rw [dest] at pt
  refine ⟨t,pt,funext fun x => Eq.trans (b := gpr a x) ?_ ?_⟩
  · exact w.agrees.agree (.reg x) (by change _ ∉ [Component.rip]; simp) rfl
  · exact e.agrees.agree (.reg x) (by change _ ∉ [Component.flags,.rip]; simp) rfl

theorem test160b (h : ToolsTrace.Cursor nameCode origin s 0x160b) :
    ∃ t, ToolsTrace.Cursor nameCode origin t
      (if (gpr s 7).toInt = -20 then 0x16ea else 0x1615) ∧ gpr t = gpr s := by
  obtain ⟨a,pa,e⟩ := ToolsTrace.exec h 0x160f
    (cmp_r64_imm8_effect_step 0x10000160b 0x48 0xff 0xec (by decide) (by decide) (by decide))
    (cmp_r64_imm8_effect_exact 0x10000160b 0x48 0xff 0xec (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  have f : CoreTransfer.status a = cmpSpec (gpr s 7) 0xffffffffffffffec := sameFlags e.flags
  obtain ⟨t,pt,w⟩ := ToolsTrace.exec pa (if cond a 4 then 0x16ea else 0x1615)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000160f)
      (jcc_rel32_effect_step 0x10000160f 4 0xd5)
      (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000160f)
      (jcc_rel32_effect_exact 0x10000160f 4 0xd5)
      (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    pa.rip rfl rfl rfl (by
      change (if cond a 4 then pcAt 0x16ea else pcAt 0x1615) = _
      cases cond a 4 <;> rfl)
  have dest : (if cond a 4 then 0x16ea else 0x1615) =
      (if (gpr s 7).toInt = -20 then 0x16ea else 0x1615) := by
    rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF]
    simp only [beq_iff_eq,← BitVec.toInt_inj,
      show (0xffffffffffffffec : Word).toInt = -20 from rfl]
  rw [dest] at pt
  refine ⟨t,pt,funext fun x => Eq.trans (b := gpr a x) ?_ ?_⟩
  · exact w.agrees.agree (.reg x) (by change _ ∉ [Component.rip]; simp) rfl
  · exact e.agrees.agree (.reg x) (by change _ ∉ [Component.flags,.rip]; simp) rfl

theorem test1615 (h : ToolsTrace.Cursor nameCode origin s 0x1615) :
    ∃ t, ToolsTrace.Cursor nameCode origin t
      (if (gpr s 7).toInt = -17 then 0x161f else 0x173b) ∧ gpr t = gpr s := by
  obtain ⟨a,pa,e⟩ := ToolsTrace.exec h 0x1619
    (cmp_r64_imm8_effect_step 0x100001615 0x48 0xff 0xef (by decide) (by decide) (by decide))
    (cmp_r64_imm8_effect_exact 0x100001615 0x48 0xff 0xef (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  have f : CoreTransfer.status a = cmpSpec (gpr s 7) 0xffffffffffffffef := sameFlags e.flags
  obtain ⟨t,pt,w⟩ := ToolsTrace.exec pa (if cond a 5 then 0x173b else 0x161f)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001619)
      (jcc_rel32_effect_step 0x100001619 5 0x11c)
      (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001619)
      (jcc_rel32_effect_exact 0x100001619 5 0x11c)
      (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    pa.rip rfl rfl rfl (by
      change (if cond a 5 then pcAt 0x173b else pcAt 0x161f) = _
      cases cond a 5 <;> rfl)
  have dest : (if cond a 5 then 0x173b else 0x161f) =
      (if (gpr s 7).toInt = -17 then 0x161f else 0x173b) := by
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]
    simp only [Bool.not_eq_true',beq_eq_false_iff_ne,ne_eq,ite_not,← BitVec.toInt_inj,
      show (0xffffffffffffffef : Word).toInt = -17 from rfl]
  rw [dest] at pt
  refine ⟨t,pt,funext fun x => Eq.trans (b := gpr a x) ?_ ?_⟩
  · exact w.agrees.agree (.reg x) (by change _ ∉ [Component.rip]; simp) rfl
  · exact e.agrees.agree (.reg x) (by change _ ∉ [Component.flags,.rip]; simp) rfl

theorem test1628 (h : ToolsTrace.Cursor nameCode origin s 0x1628) :
    ∃ t, ToolsTrace.Cursor nameCode origin t
      (if (gpr s 7).toInt ≤ -6 then 0x16c3 else 0x1632) ∧ gpr t = gpr s := by
  obtain ⟨a,pa,e⟩ := ToolsTrace.exec h 0x162c
    (cmp_r64_imm8_effect_step 0x100001628 0x48 0xff 0xfa (by decide) (by decide) (by decide))
    (cmp_r64_imm8_effect_exact 0x100001628 0x48 0xff 0xfa (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  have f : CoreTransfer.status a = cmpSpec (gpr s 7) 0xfffffffffffffffa := sameFlags e.flags
  obtain ⟨t,pt,w⟩ := ToolsTrace.exec pa (if cond a 14 then 0x16c3 else 0x1632)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000162c)
      (jcc_rel32_effect_step 0x10000162c 14 0x91)
      (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000162c)
      (jcc_rel32_effect_exact 0x10000162c 14 0x91)
      (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    pa.rip rfl rfl rfl (by
      change (if cond a 14 then pcAt 0x16c3 else pcAt 0x1632) = _
      cases cond a 14 <;> rfl)
  have dest : (if cond a 14 then 0x16c3 else 0x1632) =
      (if (gpr s 7).toInt ≤ -6 then 0x16c3 else 0x1632) := by
    rw [CoreTransfer.cond,condHolds_14,f,cmpSpec_ZF,Refine.cmpSpec_lt,Refine.beq_or_toInt_lt]
    simp only [decide_eq_true_eq,
      show (0xfffffffffffffffa : Word).toInt = -6 from rfl]
  rw [dest] at pt
  refine ⟨t,pt,funext fun x => Eq.trans (b := gpr a x) ?_ ?_⟩
  · exact w.agrees.agree (.reg x) (by change _ ∉ [Component.rip]; simp) rfl
  · exact e.agrees.agree (.reg x) (by change _ ∉ [Component.flags,.rip]; simp) rfl

theorem test1632 (h : ToolsTrace.Cursor nameCode origin s 0x1632) :
    ∃ t, ToolsTrace.Cursor nameCode origin t
      (if (gpr s 7).toInt = -5 then 0x1720 else 0x163c) ∧ gpr t = gpr s := by
  obtain ⟨a,pa,e⟩ := ToolsTrace.exec h 0x1636
    (cmp_r64_imm8_effect_step 0x100001632 0x48 0xff 0xfb (by decide) (by decide) (by decide))
    (cmp_r64_imm8_effect_exact 0x100001632 0x48 0xff 0xfb (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  have f : CoreTransfer.status a = cmpSpec (gpr s 7) 0xfffffffffffffffb := sameFlags e.flags
  obtain ⟨t,pt,w⟩ := ToolsTrace.exec pa (if cond a 4 then 0x1720 else 0x163c)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001636)
      (jcc_rel32_effect_step 0x100001636 4 0xe4)
      (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001636)
      (jcc_rel32_effect_exact 0x100001636 4 0xe4)
      (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    pa.rip rfl rfl rfl (by
      change (if cond a 4 then pcAt 0x1720 else pcAt 0x163c) = _
      cases cond a 4 <;> rfl)
  have dest : (if cond a 4 then 0x1720 else 0x163c) =
      (if (gpr s 7).toInt = -5 then 0x1720 else 0x163c) := by
    rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF]
    simp only [beq_iff_eq,← BitVec.toInt_inj,
      show (0xfffffffffffffffb : Word).toInt = -5 from rfl]
  rw [dest] at pt
  refine ⟨t,pt,funext fun x => Eq.trans (b := gpr a x) ?_ ?_⟩
  · exact w.agrees.agree (.reg x) (by change _ ∉ [Component.rip]; simp) rfl
  · exact e.agrees.agree (.reg x) (by change _ ∉ [Component.flags,.rip]; simp) rfl

theorem test163c (h : ToolsTrace.Cursor nameCode origin s 0x163c) :
    ∃ t, ToolsTrace.Cursor nameCode origin t
      (if (gpr s 7).toInt = -1 then 0x1705 else 0x1646) ∧ gpr t = gpr s := by
  obtain ⟨a,pa,e⟩ := ToolsTrace.exec h 0x1640
    (cmp_r64_imm8_effect_step 0x10000163c 0x48 0xff 0xff (by decide) (by decide) (by decide))
    (cmp_r64_imm8_effect_exact 0x10000163c 0x48 0xff 0xff (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  have f : CoreTransfer.status a = cmpSpec (gpr s 7) 0xffffffffffffffff := sameFlags e.flags
  obtain ⟨t,pt,w⟩ := ToolsTrace.exec pa (if cond a 4 then 0x1705 else 0x1646)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001640)
      (jcc_rel32_effect_step 0x100001640 4 0xbf)
      (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001640)
      (jcc_rel32_effect_exact 0x100001640 4 0xbf)
      (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    pa.rip rfl rfl rfl (by
      change (if cond a 4 then pcAt 0x1705 else pcAt 0x1646) = _
      cases cond a 4 <;> rfl)
  have dest : (if cond a 4 then 0x1705 else 0x1646) =
      (if (gpr s 7).toInt = -1 then 0x1705 else 0x1646) := by
    rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF]
    simp only [beq_iff_eq,← BitVec.toInt_inj,
      show (0xffffffffffffffff : Word).toInt = -1 from rfl]
  rw [dest] at pt
  refine ⟨t,pt,funext fun x => Eq.trans (b := gpr a x) ?_ ?_⟩
  · exact w.agrees.agree (.reg x) (by change _ ∉ [Component.rip]; simp) rfl
  · exact e.agrees.agree (.reg x) (by change _ ∉ [Component.flags,.rip]; simp) rfl

theorem test1646 (h : ToolsTrace.Cursor nameCode origin s 0x1646) :
    ∃ t, ToolsTrace.Cursor nameCode origin t
      (if (gpr s 7).toInt = -2 then 0x1650 else 0x173b) ∧ gpr t = gpr s := by
  obtain ⟨a,pa,e⟩ := ToolsTrace.exec h 0x164a
    (cmp_r64_imm8_effect_step 0x100001646 0x48 0xff 0xfe (by decide) (by decide) (by decide))
    (cmp_r64_imm8_effect_exact 0x100001646 0x48 0xff 0xfe (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  have f : CoreTransfer.status a = cmpSpec (gpr s 7) 0xfffffffffffffffe := sameFlags e.flags
  obtain ⟨t,pt,w⟩ := ToolsTrace.exec pa (if cond a 5 then 0x173b else 0x1650)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000164a)
      (jcc_rel32_effect_step 0x10000164a 5 0xeb)
      (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000164a)
      (jcc_rel32_effect_exact 0x10000164a 5 0xeb)
      (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    pa.rip rfl rfl rfl (by
      change (if cond a 5 then pcAt 0x173b else pcAt 0x1650) = _
      cases cond a 5 <;> rfl)
  have dest : (if cond a 5 then 0x173b else 0x1650) =
      (if (gpr s 7).toInt = -2 then 0x1650 else 0x173b) := by
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]
    simp only [Bool.not_eq_true',beq_eq_false_iff_ne,ne_eq,ite_not,← BitVec.toInt_inj,
      show (0xfffffffffffffffe : Word).toInt = -2 from rfl]
  rw [dest] at pt
  refine ⟨t,pt,funext fun x => Eq.trans (b := gpr a x) ?_ ?_⟩
  · exact w.agrees.agree (.reg x) (by change _ ∉ [Component.rip]; simp) rfl
  · exact e.agrees.agree (.reg x) (by change _ ∉ [Component.flags,.rip]; simp) rfl

theorem test1659 (h : ToolsTrace.Cursor nameCode origin s 0x1659) :
    ∃ t, ToolsTrace.Cursor nameCode origin t
      (if (gpr s 7).toInt ≤ -33 then 0x165f else 0x1678) ∧ gpr t = gpr s := by
  obtain ⟨a,pa,e⟩ := ToolsTrace.exec h 0x165d
    (cmp_r64_imm8_effect_step 0x100001659 0x48 0xff 0xdf (by decide) (by decide) (by decide))
    (cmp_r64_imm8_effect_exact 0x100001659 0x48 0xff 0xdf (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  have f : CoreTransfer.status a = cmpSpec (gpr s 7) 0xffffffffffffffdf := sameFlags e.flags
  obtain ⟨t,pt,w⟩ := ToolsTrace.exec pa (if cond a 15 then 0x1678 else 0x165f)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000165d)
      (jcc_rel8_effect_step 0x10000165d 15 0x19)
      (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000165d)
      (jcc_rel8_effect_exact 0x10000165d 15 0x19)
      (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    pa.rip rfl rfl rfl (by
      change (if cond a 15 then pcAt 0x1678 else pcAt 0x165f) = _
      cases cond a 15 <;> rfl)
  have dest : (if cond a 15 then 0x1678 else 0x165f) =
      (if (gpr s 7).toInt ≤ -33 then 0x165f else 0x1678) := by
    rw [CoreTransfer.cond,condHolds_15,f,cmpSpec_ZF,Refine.cmpSpec_lt,Refine.beq_or_toInt_lt]
    simp only [Bool.not_eq_true',decide_eq_false_iff_not,ite_not,
      show (0xffffffffffffffdf : Word).toInt = -33 from rfl]
  rw [dest] at pt
  refine ⟨t,pt,funext fun x => Eq.trans (b := gpr a x) ?_ ?_⟩
  · exact w.agrees.agree (.reg x) (by change _ ∉ [Component.rip]; simp) rfl
  · exact e.agrees.agree (.reg x) (by change _ ∉ [Component.flags,.rip]; simp) rfl

theorem test165f (h : ToolsTrace.Cursor nameCode origin s 0x165f) :
    ∃ t, ToolsTrace.Cursor nameCode origin t
      (if (gpr s 7).toInt = -39 then 0x16d8 else 0x1665) ∧ gpr t = gpr s := by
  obtain ⟨a,pa,e⟩ := ToolsTrace.exec h 0x1663
    (cmp_r64_imm8_effect_step 0x10000165f 0x48 0xff 0xd9 (by decide) (by decide) (by decide))
    (cmp_r64_imm8_effect_exact 0x10000165f 0x48 0xff 0xd9 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  have f : CoreTransfer.status a = cmpSpec (gpr s 7) 0xffffffffffffffd9 := sameFlags e.flags
  obtain ⟨t,pt,w⟩ := ToolsTrace.exec pa (if cond a 4 then 0x16d8 else 0x1665)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001663)
      (jcc_rel8_effect_step 0x100001663 4 0x73)
      (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001663)
      (jcc_rel8_effect_exact 0x100001663 4 0x73)
      (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    pa.rip rfl rfl rfl (by
      change (if cond a 4 then pcAt 0x16d8 else pcAt 0x1665) = _
      cases cond a 4 <;> rfl)
  have dest : (if cond a 4 then 0x16d8 else 0x1665) =
      (if (gpr s 7).toInt = -39 then 0x16d8 else 0x1665) := by
    rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF]
    simp only [beq_iff_eq,← BitVec.toInt_inj,
      show (0xffffffffffffffd9 : Word).toInt = -39 from rfl]
  rw [dest] at pt
  refine ⟨t,pt,funext fun x => Eq.trans (b := gpr a x) ?_ ?_⟩
  · exact w.agrees.agree (.reg x) (by change _ ∉ [Component.rip]; simp) rfl
  · exact e.agrees.agree (.reg x) (by change _ ∉ [Component.flags,.rip]; simp) rfl

theorem test1665 (h : ToolsTrace.Cursor nameCode origin s 0x1665) :
    ∃ t, ToolsTrace.Cursor nameCode origin t
      (if (gpr s 7).toInt = -38 then 0x166f else 0x173b) ∧ gpr t = gpr s := by
  obtain ⟨a,pa,e⟩ := ToolsTrace.exec h 0x1669
    (cmp_r64_imm8_effect_step 0x100001665 0x48 0xff 0xda (by decide) (by decide) (by decide))
    (cmp_r64_imm8_effect_exact 0x100001665 0x48 0xff 0xda (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  have f : CoreTransfer.status a = cmpSpec (gpr s 7) 0xffffffffffffffda := sameFlags e.flags
  obtain ⟨t,pt,w⟩ := ToolsTrace.exec pa (if cond a 5 then 0x173b else 0x166f)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001669)
      (jcc_rel32_effect_step 0x100001669 5 0xcc)
      (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001669)
      (jcc_rel32_effect_exact 0x100001669 5 0xcc)
      (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    pa.rip rfl rfl rfl (by
      change (if cond a 5 then pcAt 0x173b else pcAt 0x166f) = _
      cases cond a 5 <;> rfl)
  have dest : (if cond a 5 then 0x173b else 0x166f) =
      (if (gpr s 7).toInt = -38 then 0x166f else 0x173b) := by
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]
    simp only [Bool.not_eq_true',beq_eq_false_iff_ne,ne_eq,ite_not,← BitVec.toInt_inj,
      show (0xffffffffffffffda : Word).toInt = -38 from rfl]
  rw [dest] at pt
  refine ⟨t,pt,funext fun x => Eq.trans (b := gpr a x) ?_ ?_⟩
  · exact w.agrees.agree (.reg x) (by change _ ∉ [Component.rip]; simp) rfl
  · exact e.agrees.agree (.reg x) (by change _ ∉ [Component.flags,.rip]; simp) rfl

theorem test1678 (h : ToolsTrace.Cursor nameCode origin s 0x1678) :
    ∃ t, ToolsTrace.Cursor nameCode origin t
      (if (gpr s 7).toInt = -32 then 0x16e1 else 0x167e) ∧ gpr t = gpr s := by
  obtain ⟨a,pa,e⟩ := ToolsTrace.exec h 0x167c
    (cmp_r64_imm8_effect_step 0x100001678 0x48 0xff 0xe0 (by decide) (by decide) (by decide))
    (cmp_r64_imm8_effect_exact 0x100001678 0x48 0xff 0xe0 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  have f : CoreTransfer.status a = cmpSpec (gpr s 7) 0xffffffffffffffe0 := sameFlags e.flags
  obtain ⟨t,pt,w⟩ := ToolsTrace.exec pa (if cond a 4 then 0x16e1 else 0x167e)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000167c)
      (jcc_rel8_effect_step 0x10000167c 4 0x63)
      (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000167c)
      (jcc_rel8_effect_exact 0x10000167c 4 0x63)
      (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    pa.rip rfl rfl rfl (by
      change (if cond a 4 then pcAt 0x16e1 else pcAt 0x167e) = _
      cases cond a 4 <;> rfl)
  have dest : (if cond a 4 then 0x16e1 else 0x167e) =
      (if (gpr s 7).toInt = -32 then 0x16e1 else 0x167e) := by
    rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF]
    simp only [beq_iff_eq,← BitVec.toInt_inj,
      show (0xffffffffffffffe0 : Word).toInt = -32 from rfl]
  rw [dest] at pt
  refine ⟨t,pt,funext fun x => Eq.trans (b := gpr a x) ?_ ?_⟩
  · exact w.agrees.agree (.reg x) (by change _ ∉ [Component.rip]; simp) rfl
  · exact e.agrees.agree (.reg x) (by change _ ∉ [Component.flags,.rip]; simp) rfl

theorem test167e (h : ToolsTrace.Cursor nameCode origin s 0x167e) :
    ∃ t, ToolsTrace.Cursor nameCode origin t
      (if (gpr s 7).toInt = -28 then 0x1688 else 0x173b) ∧ gpr t = gpr s := by
  obtain ⟨a,pa,e⟩ := ToolsTrace.exec h 0x1682
    (cmp_r64_imm8_effect_step 0x10000167e 0x48 0xff 0xe4 (by decide) (by decide) (by decide))
    (cmp_r64_imm8_effect_exact 0x10000167e 0x48 0xff 0xe4 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  have f : CoreTransfer.status a = cmpSpec (gpr s 7) 0xffffffffffffffe4 := sameFlags e.flags
  obtain ⟨t,pt,w⟩ := ToolsTrace.exec pa (if cond a 5 then 0x173b else 0x1688)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001682)
      (jcc_rel32_effect_step 0x100001682 5 0xb3)
      (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001682)
      (jcc_rel32_effect_exact 0x100001682 5 0xb3)
      (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    pa.rip rfl rfl rfl (by
      change (if cond a 5 then pcAt 0x173b else pcAt 0x1688) = _
      cases cond a 5 <;> rfl)
  have dest : (if cond a 5 then 0x173b else 0x1688) =
      (if (gpr s 7).toInt = -28 then 0x1688 else 0x173b) := by
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]
    simp only [Bool.not_eq_true',beq_eq_false_iff_ne,ne_eq,ite_not,← BitVec.toInt_inj,
      show (0xffffffffffffffe4 : Word).toInt = -28 from rfl]
  rw [dest] at pt
  refine ⟨t,pt,funext fun x => Eq.trans (b := gpr a x) ?_ ?_⟩
  · exact w.agrees.agree (.reg x) (by change _ ∉ [Component.rip]; simp) rfl
  · exact e.agrees.agree (.reg x) (by change _ ∉ [Component.flags,.rip]; simp) rfl

theorem test1691 (h : ToolsTrace.Cursor nameCode origin s 0x1691) :
    ∃ t, ToolsTrace.Cursor nameCode origin t
      (if (gpr s 7).toInt = -24 then 0x170e else 0x1697) ∧ gpr t = gpr s := by
  obtain ⟨a,pa,e⟩ := ToolsTrace.exec h 0x1695
    (cmp_r64_imm8_effect_step 0x100001691 0x48 0xff 0xe8 (by decide) (by decide) (by decide))
    (cmp_r64_imm8_effect_exact 0x100001691 0x48 0xff 0xe8 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  have f : CoreTransfer.status a = cmpSpec (gpr s 7) 0xffffffffffffffe8 := sameFlags e.flags
  obtain ⟨t,pt,w⟩ := ToolsTrace.exec pa (if cond a 4 then 0x170e else 0x1697)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001695)
      (jcc_rel8_effect_step 0x100001695 4 0x77)
      (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001695)
      (jcc_rel8_effect_exact 0x100001695 4 0x77)
      (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    pa.rip rfl rfl rfl (by
      change (if cond a 4 then pcAt 0x170e else pcAt 0x1697) = _
      cases cond a 4 <;> rfl)
  have dest : (if cond a 4 then 0x170e else 0x1697) =
      (if (gpr s 7).toInt = -24 then 0x170e else 0x1697) := by
    rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF]
    simp only [beq_iff_eq,← BitVec.toInt_inj,
      show (0xffffffffffffffe8 : Word).toInt = -24 from rfl]
  rw [dest] at pt
  refine ⟨t,pt,funext fun x => Eq.trans (b := gpr a x) ?_ ?_⟩
  · exact w.agrees.agree (.reg x) (by change _ ∉ [Component.rip]; simp) rfl
  · exact e.agrees.agree (.reg x) (by change _ ∉ [Component.flags,.rip]; simp) rfl

theorem test1697 (h : ToolsTrace.Cursor nameCode origin s 0x1697) :
    ∃ t, ToolsTrace.Cursor nameCode origin t
      (if (gpr s 7).toInt = -22 then 0x16a1 else 0x173b) ∧ gpr t = gpr s := by
  obtain ⟨a,pa,e⟩ := ToolsTrace.exec h 0x169b
    (cmp_r64_imm8_effect_step 0x100001697 0x48 0xff 0xea (by decide) (by decide) (by decide))
    (cmp_r64_imm8_effect_exact 0x100001697 0x48 0xff 0xea (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  have f : CoreTransfer.status a = cmpSpec (gpr s 7) 0xffffffffffffffea := sameFlags e.flags
  obtain ⟨t,pt,w⟩ := ToolsTrace.exec pa (if cond a 5 then 0x173b else 0x16a1)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000169b)
      (jcc_rel32_effect_step 0x10000169b 5 0x9a)
      (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000169b)
      (jcc_rel32_effect_exact 0x10000169b 5 0x9a)
      (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    pa.rip rfl rfl rfl (by
      change (if cond a 5 then pcAt 0x173b else pcAt 0x16a1) = _
      cases cond a 5 <;> rfl)
  have dest : (if cond a 5 then 0x173b else 0x16a1) =
      (if (gpr s 7).toInt = -22 then 0x16a1 else 0x173b) := by
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]
    simp only [Bool.not_eq_true',beq_eq_false_iff_ne,ne_eq,ite_not,← BitVec.toInt_inj,
      show (0xffffffffffffffea : Word).toInt = -22 from rfl]
  rw [dest] at pt
  refine ⟨t,pt,funext fun x => Eq.trans (b := gpr a x) ?_ ?_⟩
  · exact w.agrees.agree (.reg x) (by change _ ∉ [Component.rip]; simp) rfl
  · exact e.agrees.agree (.reg x) (by change _ ∉ [Component.flags,.rip]; simp) rfl

theorem test16aa (h : ToolsTrace.Cursor nameCode origin s 0x16aa) :
    ∃ t, ToolsTrace.Cursor nameCode origin t
      (if (gpr s 7).toInt = -14 then 0x1729 else 0x16b0) ∧ gpr t = gpr s := by
  obtain ⟨a,pa,e⟩ := ToolsTrace.exec h 0x16ae
    (cmp_r64_imm8_effect_step 0x1000016aa 0x48 0xff 0xf2 (by decide) (by decide) (by decide))
    (cmp_r64_imm8_effect_exact 0x1000016aa 0x48 0xff 0xf2 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  have f : CoreTransfer.status a = cmpSpec (gpr s 7) 0xfffffffffffffff2 := sameFlags e.flags
  obtain ⟨t,pt,w⟩ := ToolsTrace.exec pa (if cond a 4 then 0x1729 else 0x16b0)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000016ae)
      (jcc_rel8_effect_step 0x1000016ae 4 0x79)
      (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000016ae)
      (jcc_rel8_effect_exact 0x1000016ae 4 0x79)
      (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    pa.rip rfl rfl rfl (by
      change (if cond a 4 then pcAt 0x1729 else pcAt 0x16b0) = _
      cases cond a 4 <;> rfl)
  have dest : (if cond a 4 then 0x1729 else 0x16b0) =
      (if (gpr s 7).toInt = -14 then 0x1729 else 0x16b0) := by
    rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF]
    simp only [beq_iff_eq,← BitVec.toInt_inj,
      show (0xfffffffffffffff2 : Word).toInt = -14 from rfl]
  rw [dest] at pt
  refine ⟨t,pt,funext fun x => Eq.trans (b := gpr a x) ?_ ?_⟩
  · exact w.agrees.agree (.reg x) (by change _ ∉ [Component.rip]; simp) rfl
  · exact e.agrees.agree (.reg x) (by change _ ∉ [Component.flags,.rip]; simp) rfl

theorem test16b0 (h : ToolsTrace.Cursor nameCode origin s 0x16b0) :
    ∃ t, ToolsTrace.Cursor nameCode origin t
      (if (gpr s 7).toInt = -13 then 0x16ba else 0x173b) ∧ gpr t = gpr s := by
  obtain ⟨a,pa,e⟩ := ToolsTrace.exec h 0x16b4
    (cmp_r64_imm8_effect_step 0x1000016b0 0x48 0xff 0xf3 (by decide) (by decide) (by decide))
    (cmp_r64_imm8_effect_exact 0x1000016b0 0x48 0xff 0xf3 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  have f : CoreTransfer.status a = cmpSpec (gpr s 7) 0xfffffffffffffff3 := sameFlags e.flags
  obtain ⟨t,pt,w⟩ := ToolsTrace.exec pa (if cond a 5 then 0x173b else 0x16ba)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000016b4)
      (jcc_rel32_effect_step 0x1000016b4 5 0x81)
      (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000016b4)
      (jcc_rel32_effect_exact 0x1000016b4 5 0x81)
      (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    pa.rip rfl rfl rfl (by
      change (if cond a 5 then pcAt 0x173b else pcAt 0x16ba) = _
      cases cond a 5 <;> rfl)
  have dest : (if cond a 5 then 0x173b else 0x16ba) =
      (if (gpr s 7).toInt = -13 then 0x16ba else 0x173b) := by
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]
    simp only [Bool.not_eq_true',beq_eq_false_iff_ne,ne_eq,ite_not,← BitVec.toInt_inj,
      show (0xfffffffffffffff3 : Word).toInt = -13 from rfl]
  rw [dest] at pt
  refine ⟨t,pt,funext fun x => Eq.trans (b := gpr a x) ?_ ?_⟩
  · exact w.agrees.agree (.reg x) (by change _ ∉ [Component.rip]; simp) rfl
  · exact e.agrees.agree (.reg x) (by change _ ∉ [Component.flags,.rip]; simp) rfl

theorem test16c3 (h : ToolsTrace.Cursor nameCode origin s 0x16c3) :
    ∃ t, ToolsTrace.Cursor nameCode origin t
      (if (gpr s 7).toInt = -9 then 0x1732 else 0x16c9) ∧ gpr t = gpr s := by
  obtain ⟨a,pa,e⟩ := ToolsTrace.exec h 0x16c7
    (cmp_r64_imm8_effect_step 0x1000016c3 0x48 0xff 0xf7 (by decide) (by decide) (by decide))
    (cmp_r64_imm8_effect_exact 0x1000016c3 0x48 0xff 0xf7 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  have f : CoreTransfer.status a = cmpSpec (gpr s 7) 0xfffffffffffffff7 := sameFlags e.flags
  obtain ⟨t,pt,w⟩ := ToolsTrace.exec pa (if cond a 4 then 0x1732 else 0x16c9)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000016c7)
      (jcc_rel8_effect_step 0x1000016c7 4 0x69)
      (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000016c7)
      (jcc_rel8_effect_exact 0x1000016c7 4 0x69)
      (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    pa.rip rfl rfl rfl (by
      change (if cond a 4 then pcAt 0x1732 else pcAt 0x16c9) = _
      cases cond a 4 <;> rfl)
  have dest : (if cond a 4 then 0x1732 else 0x16c9) =
      (if (gpr s 7).toInt = -9 then 0x1732 else 0x16c9) := by
    rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF]
    simp only [beq_iff_eq,← BitVec.toInt_inj,
      show (0xfffffffffffffff7 : Word).toInt = -9 from rfl]
  rw [dest] at pt
  refine ⟨t,pt,funext fun x => Eq.trans (b := gpr a x) ?_ ?_⟩
  · exact w.agrees.agree (.reg x) (by change _ ∉ [Component.rip]; simp) rfl
  · exact e.agrees.agree (.reg x) (by change _ ∉ [Component.flags,.rip]; simp) rfl

theorem test16c9 (h : ToolsTrace.Cursor nameCode origin s 0x16c9) :
    ∃ t, ToolsTrace.Cursor nameCode origin t
      (if (gpr s 7).toInt = -8 then 0x16cf else 0x173b) ∧ gpr t = gpr s := by
  obtain ⟨a,pa,e⟩ := ToolsTrace.exec h 0x16cd
    (cmp_r64_imm8_effect_step 0x1000016c9 0x48 0xff 0xf8 (by decide) (by decide) (by decide))
    (cmp_r64_imm8_effect_exact 0x1000016c9 0x48 0xff 0xf8 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  have f : CoreTransfer.status a = cmpSpec (gpr s 7) 0xfffffffffffffff8 := sameFlags e.flags
  obtain ⟨t,pt,w⟩ := ToolsTrace.exec pa (if cond a 5 then 0x173b else 0x16cf)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000016cd)
      (jcc_rel8_effect_step 0x1000016cd 5 0x6c)
      (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000016cd)
      (jcc_rel8_effect_exact 0x1000016cd 5 0x6c)
      (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    pa.rip rfl rfl rfl (by
      change (if cond a 5 then pcAt 0x173b else pcAt 0x16cf) = _
      cases cond a 5 <;> rfl)
  have dest : (if cond a 5 then 0x173b else 0x16cf) =
      (if (gpr s 7).toInt = -8 then 0x16cf else 0x173b) := by
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]
    simp only [Bool.not_eq_true',beq_eq_false_iff_ne,ne_eq,ite_not,← BitVec.toInt_inj,
      show (0xfffffffffffffff8 : Word).toInt = -8 from rfl]
  rw [dest] at pt
  refine ⟨t,pt,funext fun x => Eq.trans (b := gpr a x) ?_ ?_⟩
  · exact w.agrees.agree (.reg x) (by change _ ∉ [Component.rip]; simp) rfl
  · exact e.agrees.agree (.reg x) (by change _ ∉ [Component.flags,.rip]; simp) rfl

end JobChannel.HTTPS.Agent.ProcessResults.Err
