import Harness.Proofs.ProcessResultsDispatchGuard
import Harness.Proofs.ProcessResultsDeniedPath

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

namespace JobChannel.HTTPS.Agent.ProcessResults
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared
open ToolsElf (dispatchCode)

private def Reached (origin : CPU) (i : Nat) : Prop :=
  ∃ s, ToolsTrace.Cursor dispatchCode origin s i ∧ gpr s = gpr origin ∧
    ∃ u, ToolsTrace.Step origin u ∧ ProcessTools.Path ProcessTools.OffGate u s

variable {origin : CPU} {v : BitVec 32}

private theorem signedSplit (tag : dword origin 3 = v) (site : Binary.Site dispatchCode origin 0x18e1) :
    Reached origin (if !decide (v.toInt ≤ 2) then 0x19b3 else 0x18ea) := by
  have h := site.tracked
  obtain ⟨a,ha,first,test⟩ := execStep h 0x18e4
    (cmp_r32_imm8_effect_step 0x1000018e1 0xfb 0x2 (by decide) (by decide))
    (cmp_r32_imm8_effect_exact 0x1000018e1 0xfb 0x2 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  have condEq : cond a 15 = !decide ((dword origin 3).toInt ≤ 0x2) := by
    have f : CoreTransfer.status a = cmpSpec (dword origin 3) 0x2 := sameFlags test.flags
    rw [CoreTransfer.cond,condHolds_15,f,cmpSpec_ZF,Refine.cmpSpec_lt,Refine.beq_or_toInt_lt]
    rfl
  obtain ⟨b,hb,second,jump⟩ := execStep ha (if cond a 15 then 0x19b3 else 0x18ea)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000018e4)
      (jcc_rel32_effect_step 0x1000018e4 15 0xc9)
      (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) ha.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000018e4)
      (jcc_rel32_effect_exact 0x1000018e4 15 0xc9)
      (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) ha.wide)⟩))
    ha.rip rfl rfl rfl (by change (if cond a 15 then pcAt 0x19b3 else pcAt 0x18ea) = _; cases cond a 15 <;> rfl)
  rw [condEq,tag] at hb
  have tested : gpr a = gpr origin :=
    funext fun j => test.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  have jumped : gpr b = gpr a :=
    funext fun j => jump.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl
  have middle : ProcessTools.OffGate a := by
    unfold ProcessTools.OffGate
    rw [ha.rip]
    decide
  exact ⟨b,hb,jumped.trans tested,a,first,.cons middle second (.nil _)⟩

private theorem testZero (tag : dword origin 3 = v) (seen : Reached origin 0x18ea) :
    Reached origin (if v == 0 then 0x1a2f else 0x18f2) := by
  obtain ⟨s,h,regs,u,entry,path⟩ := seen
  obtain ⟨a,ha,first,test⟩ := execStep h 0x18ec
    (test_r32_r32_effect_step 0x1000018ea 0xdb (by decide))
    (test_r32_r32_effect_exact 0x1000018ea 0xdb (by decide))
    h.rip rfl rfl rfl rfl
  have condEq : cond a 4 = (dword s 3 == 0) := by
    have z : (CoreTransfer.status a).ZF = ((dword s 3 &&& dword s 3) == 0) := test.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,z,BitVec.and_self]
  obtain ⟨b,hb,second,jump⟩ := execStep ha (if cond a 4 then 0x1a2f else 0x18f2)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000018ec)
      (jcc_rel32_effect_step 0x1000018ec 4 0x13d)
      (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) ha.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000018ec)
      (jcc_rel32_effect_exact 0x1000018ec 4 0x13d)
      (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) ha.wide)⟩))
    ha.rip rfl rfl rfl (by change (if cond a 4 then pcAt 0x1a2f else pcAt 0x18f2) = _; cases cond a 4 <;> rfl)
  have saved : dword s 3 = v := by rw [dword,regs]; exact tag
  rw [condEq,saved] at hb
  have tested : gpr a = gpr s :=
    funext fun j => test.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  have jumped : gpr b = gpr a :=
    funext fun j => jump.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl
  have before : ProcessTools.OffGate s := by
    unfold ProcessTools.OffGate
    rw [h.rip]
    decide
  have middle : ProcessTools.OffGate a := by
    unfold ProcessTools.OffGate
    rw [ha.rip]
    decide
  exact ⟨b,hb,jumped.trans (tested.trans regs),u,entry,
    path.join (.cons before first (.cons middle second (.nil _)))⟩

private theorem testOne (tag : dword origin 3 = v) (seen : Reached origin 0x18f2) :
    Reached origin (if v == 0x1 then 0x1d87 else 0x18fb) := by
  obtain ⟨s,h,regs,u,entry,path⟩ := seen
  obtain ⟨a,ha,first,test⟩ := execStep h 0x18f5
    (cmp_r32_imm8_effect_step 0x1000018f2 0xfb 0x1 (by decide) (by decide))
    (cmp_r32_imm8_effect_exact 0x1000018f2 0xfb 0x1 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  have condEq : cond a 4 = (dword s 3 == 0x1) := by
    have f : CoreTransfer.status a = cmpSpec (dword s 3) 0x1 := sameFlags test.flags
    rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF]
  obtain ⟨b,hb,second,jump⟩ := execStep ha (if cond a 4 then 0x1d87 else 0x18fb)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000018f5)
      (jcc_rel32_effect_step 0x1000018f5 4 0x48c)
      (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) ha.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000018f5)
      (jcc_rel32_effect_exact 0x1000018f5 4 0x48c)
      (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) ha.wide)⟩))
    ha.rip rfl rfl rfl (by change (if cond a 4 then pcAt 0x1d87 else pcAt 0x18fb) = _; cases cond a 4 <;> rfl)
  have saved : dword s 3 = v := by rw [dword,regs]; exact tag
  rw [condEq,saved] at hb
  have tested : gpr a = gpr s :=
    funext fun j => test.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  have jumped : gpr b = gpr a :=
    funext fun j => jump.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl
  have before : ProcessTools.OffGate s := by
    unfold ProcessTools.OffGate
    rw [h.rip]
    decide
  have middle : ProcessTools.OffGate a := by
    unfold ProcessTools.OffGate
    rw [ha.rip]
    decide
  exact ⟨b,hb,jumped.trans (tested.trans regs),u,entry,
    path.join (.cons before first (.cons middle second (.nil _)))⟩

private theorem testTwo (tag : dword origin 3 = v) (seen : Reached origin 0x18fb) :
    Reached origin (if (!(v == 0x2)) then 0x1c35 else 0x1904) := by
  obtain ⟨s,h,regs,u,entry,path⟩ := seen
  obtain ⟨a,ha,first,test⟩ := execStep h 0x18fe
    (cmp_r32_imm8_effect_step 0x1000018fb 0xfb 0x2 (by decide) (by decide))
    (cmp_r32_imm8_effect_exact 0x1000018fb 0xfb 0x2 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  have condEq : cond a 5 = !(dword s 3 == 0x2) := by
    have f : CoreTransfer.status a = cmpSpec (dword s 3) 0x2 := sameFlags test.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]
  obtain ⟨b,hb,second,jump⟩ := execStep ha (if cond a 5 then 0x1c35 else 0x1904)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000018fe)
      (jcc_rel32_effect_step 0x1000018fe 5 0x331)
      (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) ha.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000018fe)
      (jcc_rel32_effect_exact 0x1000018fe 5 0x331)
      (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) ha.wide)⟩))
    ha.rip rfl rfl rfl (by change (if cond a 5 then pcAt 0x1c35 else pcAt 0x1904) = _; cases cond a 5 <;> rfl)
  have saved : dword s 3 = v := by rw [dword,regs]; exact tag
  rw [condEq,saved] at hb
  have tested : gpr a = gpr s :=
    funext fun j => test.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  have jumped : gpr b = gpr a :=
    funext fun j => jump.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl
  have before : ProcessTools.OffGate s := by
    unfold ProcessTools.OffGate
    rw [h.rip]
    decide
  have middle : ProcessTools.OffGate a := by
    unfold ProcessTools.OffGate
    rw [ha.rip]
    decide
  exact ⟨b,hb,jumped.trans (tested.trans regs),u,entry,
    path.join (.cons before first (.cons middle second (.nil _)))⟩

private theorem testThree (tag : dword origin 3 = v) (seen : Reached origin 0x19b3) :
    Reached origin (if v == 0x3 then 0x1b4c else 0x19bc) := by
  obtain ⟨s,h,regs,u,entry,path⟩ := seen
  obtain ⟨a,ha,first,test⟩ := execStep h 0x19b6
    (cmp_r32_imm8_effect_step 0x1000019b3 0xfb 0x3 (by decide) (by decide))
    (cmp_r32_imm8_effect_exact 0x1000019b3 0xfb 0x3 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  have condEq : cond a 4 = (dword s 3 == 0x3) := by
    have f : CoreTransfer.status a = cmpSpec (dword s 3) 0x3 := sameFlags test.flags
    rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF]
  obtain ⟨b,hb,second,jump⟩ := execStep ha (if cond a 4 then 0x1b4c else 0x19bc)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000019b6)
      (jcc_rel32_effect_step 0x1000019b6 4 0x190)
      (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) ha.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000019b6)
      (jcc_rel32_effect_exact 0x1000019b6 4 0x190)
      (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) ha.wide)⟩))
    ha.rip rfl rfl rfl (by change (if cond a 4 then pcAt 0x1b4c else pcAt 0x19bc) = _; cases cond a 4 <;> rfl)
  have saved : dword s 3 = v := by rw [dword,regs]; exact tag
  rw [condEq,saved] at hb
  have tested : gpr a = gpr s :=
    funext fun j => test.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  have jumped : gpr b = gpr a :=
    funext fun j => jump.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl
  have before : ProcessTools.OffGate s := by
    unfold ProcessTools.OffGate
    rw [h.rip]
    decide
  have middle : ProcessTools.OffGate a := by
    unfold ProcessTools.OffGate
    rw [ha.rip]
    decide
  exact ⟨b,hb,jumped.trans (tested.trans regs),u,entry,
    path.join (.cons before first (.cons middle second (.nil _)))⟩

private theorem testFour (tag : dword origin 3 = v) (seen : Reached origin 0x19bc) :
    Reached origin (if v == 0x4 then 0x1e7f else 0x19c5) := by
  obtain ⟨s,h,regs,u,entry,path⟩ := seen
  obtain ⟨a,ha,first,test⟩ := execStep h 0x19bf
    (cmp_r32_imm8_effect_step 0x1000019bc 0xfb 0x4 (by decide) (by decide))
    (cmp_r32_imm8_effect_exact 0x1000019bc 0xfb 0x4 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  have condEq : cond a 4 = (dword s 3 == 0x4) := by
    have f : CoreTransfer.status a = cmpSpec (dword s 3) 0x4 := sameFlags test.flags
    rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF]
  obtain ⟨b,hb,second,jump⟩ := execStep ha (if cond a 4 then 0x1e7f else 0x19c5)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000019bf)
      (jcc_rel32_effect_step 0x1000019bf 4 0x4ba)
      (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) ha.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000019bf)
      (jcc_rel32_effect_exact 0x1000019bf 4 0x4ba)
      (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) ha.wide)⟩))
    ha.rip rfl rfl rfl (by change (if cond a 4 then pcAt 0x1e7f else pcAt 0x19c5) = _; cases cond a 4 <;> rfl)
  have saved : dword s 3 = v := by rw [dword,regs]; exact tag
  rw [condEq,saved] at hb
  have tested : gpr a = gpr s :=
    funext fun j => test.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  have jumped : gpr b = gpr a :=
    funext fun j => jump.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl
  have before : ProcessTools.OffGate s := by
    unfold ProcessTools.OffGate
    rw [h.rip]
    decide
  have middle : ProcessTools.OffGate a := by
    unfold ProcessTools.OffGate
    rw [ha.rip]
    decide
  exact ⟨b,hb,jumped.trans (tested.trans regs),u,entry,
    path.join (.cons before first (.cons middle second (.nil _)))⟩

private theorem testFive (tag : dword origin 3 = v) (seen : Reached origin 0x19c5) :
    Reached origin (if (!(v == 0x5)) then 0x1c35 else 0x19ce) := by
  obtain ⟨s,h,regs,u,entry,path⟩ := seen
  obtain ⟨a,ha,first,test⟩ := execStep h 0x19c8
    (cmp_r32_imm8_effect_step 0x1000019c5 0xfb 0x5 (by decide) (by decide))
    (cmp_r32_imm8_effect_exact 0x1000019c5 0xfb 0x5 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  have condEq : cond a 5 = !(dword s 3 == 0x5) := by
    have f : CoreTransfer.status a = cmpSpec (dword s 3) 0x5 := sameFlags test.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]
  obtain ⟨b,hb,second,jump⟩ := execStep ha (if cond a 5 then 0x1c35 else 0x19ce)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000019c8)
      (jcc_rel32_effect_step 0x1000019c8 5 0x267)
      (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) ha.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000019c8)
      (jcc_rel32_effect_exact 0x1000019c8 5 0x267)
      (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) ha.wide)⟩))
    ha.rip rfl rfl rfl (by change (if cond a 5 then pcAt 0x1c35 else pcAt 0x19ce) = _; cases cond a 5 <;> rfl)
  have saved : dword s 3 = v := by rw [dword,regs]; exact tag
  rw [condEq,saved] at hb
  have tested : gpr a = gpr s :=
    funext fun j => test.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  have jumped : gpr b = gpr a :=
    funext fun j => jump.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl
  have before : ProcessTools.OffGate s := by
    unfold ProcessTools.OffGate
    rw [h.rip]
    decide
  have middle : ProcessTools.OffGate a := by
    unfold ProcessTools.OffGate
    rw [ha.rip]
    decide
  exact ⟨b,hb,jumped.trans (tested.trans regs),u,entry,
    path.join (.cons before first (.cons middle second (.nil _)))⟩

theorem selectToolTraced : SelectToolTraced := by
  intro s tool site tag
  have sides := signedSplit tag site
  cases tool with
  | listDir => exact testZero tag sides
  | readFile => exact testOne tag (testZero tag sides)
  | writeFile => exact testTwo tag (testOne tag (testZero tag sides))
  | stat => exact testThree tag sides
  | chmod => exact testFour tag (testThree tag sides)
  | rename => exact testFive tag (testFour tag (testThree tag sides))
  | run => exact testFive tag (testFour tag (testThree tag sides))

end JobChannel.HTTPS.Agent.ProcessResults
