import Harness.Proofs.ProcessToolsFullOps

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 1500000

namespace JobChannel.HTTPS.Agent.ProcessTools.Installer.Full
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open ToolsShared ToolsArgs
open ToolsElf (fullCode)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {origin s t : CPU}

private theorem at10d0 (h : ToolsTrace.Cursor fullCode origin s 0x10d0) :
    ∃ t, ToolsTrace.Cursor fullCode origin t 0x10d5 ∧
      gpr t = setReg (gpr s) 1 (1) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x10d5
    (mov_r32_imm32_effect_step 0x1000010d0 0xb9 (by decide) 0x1)
    (mov_r32_imm32_effect_exact 0x1000010d0 0xb9 (by decide) 0x1)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

private theorem at10d5 (h : ToolsTrace.Cursor fullCode origin s 0x10d5) :
    ∃ t, ToolsTrace.Cursor fullCode origin t 0x10d8 ∧
      gpr t = gpr s ∧ cond t 8 = (gpr s 0).msb ∧ cond t 4 = (gpr s 0 == 0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x10d8
    (test_r64_r64_effect_step 0x1000010d5 0x48 0xc0 (by decide) (by decide))
    (test_r64_r64_effect_exact 0x1000010d5 0x48 0xc0 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have z : (CoreTransfer.status t).SF = (gpr s 0 &&& gpr s 0).msb := e.flags.2.2.2.2.1
    rw [CoreTransfer.cond,condHolds_8,z,BitVec.and_self]
  · have z : (CoreTransfer.status t).ZF = ((gpr s 0 &&& gpr s 0) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,z,BitVec.and_self]

private theorem at10d8 (h : ToolsTrace.Cursor fullCode origin s 0x10d8) :
    ∃ t, ToolsTrace.Cursor fullCode origin t (if cond s 8 then 0x10e8 else 0x10da) ∧
      gpr t = gpr s ∧ cond t 4 = cond s 4 := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 8 then 0x10e8 else 0x10da)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000010d8) (jcc_rel8_effect_step 0x1000010d8 8 0xe) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000010d8) (jcc_rel8_effect_exact 0x1000010d8 8 0xe) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    h.rip rfl rfl rfl (by change (if cond s 8 then pcAt 0x10e8 else pcAt 0x10da) = _; cases cond s 8 <;> rfl)
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl
  · have f : CoreTransfer.status t = CoreTransfer.status s :=
      e.agrees.agree .flags (by change _ ∉ [Component.rip]; decide) rfl
    rw [CoreTransfer.cond,CoreTransfer.cond,f]

private theorem at10da (h : ToolsTrace.Cursor fullCode origin s 0x10da) :
    ∃ t, ToolsTrace.Cursor fullCode origin t (if cond s 4 then 0x10f2 else 0x10dc) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 4 then 0x10f2 else 0x10dc)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000010da) (jcc_rel8_effect_step 0x1000010da 4 0x16) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000010da) (jcc_rel8_effect_exact 0x1000010da 4 0x16) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x10f2 else pcAt 0x10dc) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem at10dc (h : ToolsTrace.Cursor fullCode origin s 0x10dc) :
    ∃ t, ToolsTrace.Cursor fullCode origin t 0x10df ∧
      gpr t = setReg (gpr s) 8 (gpr s 8 + gpr s 0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x10df
    (add_r64_r64_effect_step 0x1000010dc 0x49 0xc0 (by decide) (by decide))
    (add_r64_r64_effect_exact 0x1000010dc 0x49 0xc0 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 8) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 8,.flags,.rip]; simp; exact ne) rfl

private theorem at10df (h : ToolsTrace.Cursor fullCode origin s 0x10df) :
    ∃ t, ToolsTrace.Cursor fullCode origin t 0x10e1 ∧
      gpr t = setReg (gpr s) 1 ((dword s 1 ^^^ dword s 1).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x10e1
    (xor_r32_r32_effect_step 0x1000010df 0xc9 (by decide))
    (xor_r32_r32_effect_exact 0x1000010df 0xc9 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl

private theorem at10e1 (h : ToolsTrace.Cursor fullCode origin s 0x10e1) :
    ∃ t, ToolsTrace.Cursor fullCode origin t 0x10e4 ∧
      gpr t = gpr s ∧ cond t 4 = ((octet s 1 &&& 1) == 0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x10e4
    (test_r8_imm8_low_effect_step 0x1000010e1 0xc1 0x1 (by decide) (by decide) (by decide))
    (test_r8_imm8_low_effect_exact 0x1000010e1 0xc1 0x1 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have z : (CoreTransfer.status t).ZF = ((octet s 1 &&& 1) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,z]

private theorem at10e4 (h : ToolsTrace.Cursor fullCode origin s 0x10e4) :
    ∃ t, ToolsTrace.Cursor fullCode origin t (if cond s 4 then 0x1100 else 0x10e6) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 4 then 0x1100 else 0x10e6)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000010e4) (jcc_rel8_effect_step 0x1000010e4 4 0x1a) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000010e4) (jcc_rel8_effect_exact 0x1000010e4 4 0x1a) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x1100 else pcAt 0x10e6) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem at10e8 (h : ToolsTrace.Cursor fullCode origin s 0x10e8) :
    ∃ t, ToolsTrace.Cursor fullCode origin t 0x10eb ∧
      gpr t = setReg (gpr s) 15 (gpr s 0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x10eb
    (mov_r64_r64_effect_step 0x1000010e8 0x49 0xc7 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x1000010e8 0x49 0xc7 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 15) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 15,.rip]; simp; exact ne) rfl

private theorem at10eb (h : ToolsTrace.Cursor fullCode origin s 0x10eb) :
    ∃ t, ToolsTrace.Cursor fullCode origin t 0x10ee ∧
      gpr t = gpr s ∧ cond t 4 = ((octet s 1 &&& 1) == 0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x10ee
    (test_r8_imm8_low_effect_step 0x1000010eb 0xc1 0x1 (by decide) (by decide) (by decide))
    (test_r8_imm8_low_effect_exact 0x1000010eb 0xc1 0x1 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have z : (CoreTransfer.status t).ZF = ((octet s 1 &&& 1) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,z]

private theorem at10ee (h : ToolsTrace.Cursor fullCode origin s 0x10ee) :
    ∃ t, ToolsTrace.Cursor fullCode origin t (if cond s 4 then 0x1100 else 0x10f0) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 4 then 0x1100 else 0x10f0)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000010ee) (jcc_rel8_effect_step 0x1000010ee 4 0x10) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000010ee) (jcc_rel8_effect_exact 0x1000010ee 4 0x10) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x1100 else pcAt 0x10f0) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem at10f0 (h : ToolsTrace.Cursor fullCode origin s 0x10f0) :
    ∃ t, ToolsTrace.Cursor fullCode origin t 0x1112 ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1112
    (jmp_rel8_effect_step_data 0x1000010f0 0x20 (Nat.lt_of_lt_of_le (by decide) h.wide))
    (jmp_rel8_effect_exact_data 0x1000010f0 0x20 (Nat.lt_of_lt_of_le (by decide) h.wide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem at1100 (h : ToolsTrace.Cursor fullCode origin s 0x1100) :
    ∃ t, ToolsTrace.Cursor fullCode origin t 0x1103 ∧
      gpr t = gpr s ∧ cond t 2 = decide ((gpr s 8).toNat < (gpr s 9).toNat) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1103
    (cmp_r64_r64_effect_step 0x100001100 0x4d 0xc8 (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x100001100 0x4d 0xc8 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (gpr s 8) (gpr s 9) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_2,f,Refine.cmpSpec_CF]

private theorem at1103 (h : ToolsTrace.Cursor fullCode origin s 0x1103) :
    ∃ t, ToolsTrace.Cursor fullCode origin t (if cond s 2 then 0x1060 else 0x1109) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 2 then 0x1060 else 0x1109)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001103) (jcc_rel32_effect_step 0x100001103 2 0xffffff57) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001103) (jcc_rel32_effect_exact 0x100001103 2 0xffffff57) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    h.rip rfl rfl rfl (by change (if cond s 2 then pcAt 0x1060 else pcAt 0x1109) = _; cases cond s 2 <;> rfl)
  refine ⟨t,go,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem at1109 (h : ToolsTrace.Cursor fullCode origin s 0x1109) :
    ∃ t, ToolsTrace.Cursor fullCode origin t 0x1115 ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1115
    (jmp_rel8_effect_step_data 0x100001109 0xa (Nat.lt_of_lt_of_le (by decide) h.wide))
    (jmp_rel8_effect_exact_data 0x100001109 0xa (Nat.lt_of_lt_of_le (by decide) h.wide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem at1112 (h : ToolsTrace.Cursor fullCode origin s 0x1112) :
    ∃ t, ToolsTrace.Cursor fullCode origin t 0x1115 ∧
      gpr t = setReg (gpr s) 8 (gpr s 15) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1115
    (mov_r64_r64_effect_step 0x100001112 0x4d 0xf8 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100001112 0x4d 0xf8 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 8) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 8,.rip]; simp; exact ne) rfl

theorem at1115 (h : ToolsTrace.Cursor fullCode origin s 0x1115) :
    ∃ t, ToolsTrace.Cursor fullCode origin t 0x1119 ∧
      gpr t = setReg (gpr s) 4 (gpr s 4 + 8) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1119
    (add_r64_imm8_effect_step 0x100001115 0x48 0xc4 0x8 (by decide) (by decide) (by decide))
    (add_r64_imm8_effect_exact 0x100001115 0x48 0xc4 0x8 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 4) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 4,.flags,.rip]; simp; exact ne) rfl

theorem at111f (h : ToolsTrace.Cursor fullCode origin s 0x111f) :
    ∃ t, ToolsTrace.Cursor fullCode origin t 0x1122 ∧
      gpr t = setReg (gpr s) 0 (gpr s 8) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1122
    (mov_r64_r64_effect_step 0x10000111f 0x4c 0xc0 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x10000111f 0x4c 0xc0 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem classify (h : Binary.Site fullCode s 0x1074)
    (retry : gpr s 0 ≠ 0xfffffffffffffff5)
    (nz : gpr s 0 ≠ 0) :
    ∃ t, ToolsTrace.Cursor fullCode s t (if (gpr s 0).msb then 0x10e8 else 0x10dc) ∧
      gpr t = setReg (gpr s) 1 1 := by
  obtain ⟨a,pa,ga⟩ := ToolsEffects.writeWouldBlock_traced h
  have br : (gpr s 0 == (0xfffffffffffffff5#64)) = false :=
    Bool.eq_false_iff.mpr (fun eq => retry (beq_iff_eq.mp eq))
  have proceed : (!(gpr s 0 == (0xfffffffffffffff5#64))) = true := by simp only [br, Bool.not_false]
  rw [ite_eq_left proceed] at pa
  obtain ⟨b,pb,gb⟩ := at10d0 pa
  obtain ⟨c,pc,gc,sg,eq⟩ := at10d5 pb
  obtain ⟨d,pd,gd,z⟩ := at10d8 pc
  have val : gpr b 0 = gpr s 0 := by rw [gb,ga]; rfl
  rw [sg,val] at pd
  have regs : gpr d = setReg (gpr s) 1 1 := by rw [gd,gc,gb,ga]
  cases sign : (gpr s 0).msb with
  | false =>
    rw [sign,ite_eq_right (by decide)] at pd
    obtain ⟨t,pt,gt⟩ := at10da pd
    rw [z,eq,val,ite_eq_right (fun yes => nz (beq_iff_eq.mp yes))] at pt
    exact ⟨t,pt,gt.trans regs⟩
  | true =>
    rw [sign,ite_eq_left rfl] at pd
    exact ⟨d,pd,regs⟩

theorem failed (p : ToolsTrace.Cursor fullCode origin s 0x10e8)
    (one : gpr s 1 = 1) :
    ∃ t, ToolsTrace.Cursor fullCode origin t 0x1115 ∧
      gpr t 8 = gpr s 0 ∧ ∀ j ∈ ([4,5,12,13] : List Reg), gpr t j = gpr s j := by
  obtain ⟨a,pa,ga⟩ := at10e8 p
  obtain ⟨b,pb,gb,f⟩ := at10eb pa
  obtain ⟨c,pc,gc⟩ := at10ee pb
  have v : octet a 1 = 1 := by
    unfold octet
    rw [ga]
    change (gpr s 1).setWidth 8 = _
    rw [one]
    rfl
  rw [f,v,ite_eq_right (by decide)] at pc
  obtain ⟨d,pd,gd⟩ := at10f0 pc
  obtain ⟨t,pt,gt⟩ := at1112 pd
  refine ⟨t,pt,?_⟩
  rw [gt,gd,gc,gb,ga]
  refine ⟨rfl,?_⟩
  intro r hr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl <;> rfl

theorem count (p : ToolsTrace.Cursor fullCode origin s 0x10dc) :
    ∃ t, ToolsTrace.Cursor fullCode origin t 0x1100 ∧
      gpr t 8 = gpr s 8 + gpr s 0 ∧
      ∀ j ∈ ([3,4,5,9,10,12,13,14] : List Reg), gpr t j = gpr s j := by
  obtain ⟨a,pa,ga⟩ := at10dc p
  obtain ⟨b,pb,gb⟩ := at10df pa
  obtain ⟨c,pc,gc,f⟩ := at10e1 pb
  obtain ⟨t,pt,gt⟩ := at10e4 pc
  rw [BitVec.xor_self] at gb
  have v : octet b 1 = 0 := by unfold octet; rw [gb]; rfl
  rw [f,v,ite_eq_left (by decide)] at pt
  refine ⟨t,pt,?_⟩
  rw [gt,gc,gb,ga]
  refine ⟨rfl,?_⟩
  intro r hr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem testCount (p : ToolsTrace.Cursor fullCode origin s 0x1100) :
    ∃ t, ToolsTrace.Cursor fullCode origin t
      (if (gpr s 8).toNat < (gpr s 9).toNat then 0x1060 else 0x1115) ∧
      gpr t = gpr s := by
  obtain ⟨a,pa,ga,f⟩ := at1100 p
  obtain ⟨b,pb,gb⟩ := at1103 pa
  simp only [f,decide_eq_true_eq] at pb
  by_cases l : (gpr s 8).toNat < (gpr s 9).toNat
  · rw [ite_eq_left l] at pb ⊢
    exact ⟨b,pb,gb.trans ga⟩
  · rw [ite_eq_right l] at pb ⊢
    obtain ⟨t,pt,gt⟩ := at1109 pb
    exact ⟨t,pt,gt.trans (gb.trans ga)⟩

end JobChannel.HTTPS.Agent.ProcessTools.Installer.Full
