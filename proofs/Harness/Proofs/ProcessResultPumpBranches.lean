import Harness.Proofs.ProcessResultPumpSpec

set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2500000
set_option autoImplicit false
namespace JobChannel.HTTPS.Agent.ProcessResults.Run.DrainLoop
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared Harness.Spec.Headline Harness.Spec.Runtime
open _root_.JobChannel.Harness
open Harness.Proofs.ProcessDisclosure

open ToolsEffects (body1c35 body1c35Found)
variable {s t u origin : CPU}

private theorem at1cc9 (h : ToolsTrace.Cursor body1c35 origin s 0x1cc9) :
    ∃ t, ToolsTrace.Cursor body1c35 origin t 0x1ccd ∧
      gpr t = gpr s ∧
      cond t 4 = ((gpr s 0) == (0xfffffffffffffff5#64)) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1ccd
    (cmp_r64_imm8_effect_step 0x100001cc9 0x48 0xf8 0xf5 (by decide) (by decide) (by decide))
    (cmp_r64_imm8_effect_exact 0x100001cc9 0x48 0xf8 0xf5 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (gpr s 0) (0xfffffffffffffff5#64) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF]

private theorem at1ccd (h : ToolsTrace.Cursor body1c35 origin s 0x1ccd) :
    ∃ t, ToolsTrace.Cursor body1c35 origin t (if cond s 4 then 0x1c90 else 0x1ccf) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 4 then 0x1c90 else 0x1ccf)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001ccd) (jcc_rel8_effect_step 0x100001ccd 4 0xc1) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001ccd) (jcc_rel8_effect_exact 0x100001ccd 4 0xc1) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x1c90 else pcAt 0x1ccf) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem readRetry (h : Binary.Site body1c35 s 0x1cc9) :
    ∃ t, ToolsTrace.Cursor body1c35 s t (if ((gpr s 0) == (0xfffffffffffffff5#64)) then 0x1c90 else 0x1ccf) ∧ gpr t = gpr s := by
  obtain ⟨a,pa,ea,f⟩ := at1cc9 h.tracked
  obtain ⟨t,pt,et⟩ := at1ccd pa
  rw [f] at pt
  exact ⟨t,pt,et.trans ea⟩

private theorem at1ccf (h : ToolsTrace.Cursor body1c35 origin s 0x1ccf) :
    ∃ t, ToolsTrace.Cursor body1c35 origin t 0x1cd2 ∧
      gpr t = gpr s ∧
      cond t 14 = ((gpr s 0) == 0 || (gpr s 0).msb) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1cd2
    (test_r64_r64_effect_step 0x100001ccf 0x48 0xc0 (by decide) (by decide))
    (test_r64_r64_effect_exact 0x100001ccf 0x48 0xc0 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have z : (CoreTransfer.status t).ZF = (((gpr s 0) &&& (gpr s 0)) == 0) := e.flags.2.2.2.1
    have f : (CoreTransfer.status t).SF = ((gpr s 0) &&& (gpr s 0)).msb := e.flags.2.2.2.2.1
    have o : (CoreTransfer.status t).OF = false := e.flags.2.2.2.2.2
    rw [CoreTransfer.cond,condHolds_14,z,f,o,BitVec.and_self]
    simp

private theorem at1cd2 (h : ToolsTrace.Cursor body1c35 origin s 0x1cd2) :
    ∃ t, ToolsTrace.Cursor body1c35 origin t (if cond s 14 then 0x1cff else 0x1cd4) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 14 then 0x1cff else 0x1cd4)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001cd2) (jcc_rel8_effect_step 0x100001cd2 14 0x2b) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001cd2) (jcc_rel8_effect_exact 0x100001cd2 14 0x2b) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    h.rip rfl rfl rfl (by change (if cond s 14 then pcAt 0x1cff else pcAt 0x1cd4) = _; cases cond s 14 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem readStop (h : Binary.Site body1c35 s 0x1ccf) :
    ∃ t, ToolsTrace.Cursor body1c35 s t (if ((gpr s 0) == 0 || (gpr s 0).msb) then 0x1cff else 0x1cd4) ∧ gpr t = gpr s := by
  obtain ⟨a,pa,ea,f⟩ := at1ccf h.tracked
  obtain ⟨t,pt,et⟩ := at1cd2 pa
  rw [f] at pt
  exact ⟨t,pt,et.trans ea⟩

private theorem at1cb3 (h : ToolsTrace.Cursor body1c35 origin s 0x1cb3) :
    ∃ t, ToolsTrace.Cursor body1c35 origin t 0x1cb5 ∧
      gpr t = setReg (gpr s) 0 ((dword s 0 ^^^ dword s 0).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1cb5
    (xor_r32_r32_effect_step 0x100001cb3 0xc0 (by decide))
    (xor_r32_r32_effect_exact 0x100001cb3 0xc0 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

private theorem at1cb5 (h : ToolsTrace.Cursor body1c35 origin s 0x1cb5) :
    ∃ t, ToolsTrace.Cursor body1c35 origin t 0x1cb7 ∧
      gpr t = gpr s ∧
      cond t 5 = !((octet s 0) == 0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1cb7
    (test_r8_r8_effect_step 0x100001cb5 0xc0 (by decide) (by decide) (by decide))
    (test_r8_r8_effect_exact 0x100001cb5 0xc0 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have z : (CoreTransfer.status t).ZF = (((octet s 0) &&& (octet s 0)) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_5,z,BitVec.and_self]

private theorem at1cb7 (h : ToolsTrace.Cursor body1c35 origin s 0x1cb7) :
    ∃ t, ToolsTrace.Cursor body1c35 origin t (if cond s 5 then 0x1d05 else 0x1cb9) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 5 then 0x1d05 else 0x1cb9)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001cb7) (jcc_rel8_effect_step 0x100001cb7 5 0x4c) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001cb7) (jcc_rel8_effect_exact 0x100001cb7 5 0x4c) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0x1d05 else pcAt 0x1cb9) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem continueDrain (h : Binary.Site body1c35 s 0x1cb3) :
    ∃ t, ToolsTrace.Cursor body1c35 s t 0x1cb9 ∧ gpr t 4 = gpr s 4 ∧ gpr t 5 = gpr s 5 ∧ gpr t 14 = gpr s 14 ∧ gpr t 12 = gpr s 12 ∧ gpr t 15 = gpr s 15 ∧ gpr t 3 = gpr s 3 := by
  obtain ⟨a,pa,ea⟩ := at1cb3 h.tracked
  obtain ⟨b,pb,eb,f⟩ := at1cb5 pa
  obtain ⟨t,pt,et⟩ := at1cb7 pb
  have z : octet a 0 = 0 := by rw [octet,ea,BitVec.xor_self]; rfl
  rw [f,z] at pt
  exact ⟨t,pt,by rw [et,eb,ea]; exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩⟩

private theorem at1cff (h : ToolsTrace.Cursor body1c35 origin s 0x1cff) :
    ∃ t, ToolsTrace.Cursor body1c35 origin t 0x1d01 ∧
      gpr t = setReg (gpr s) 0 (mergeGPR 8 1 (gpr s 0)) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1d01
    (mov_r8_imm8_effect_step 0x100001cff 0xb0 (by decide) 1)
    (mov_r8_imm8_effect_exact 0x100001cff 0xb0 (by decide) 1)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

private theorem at1d01 (h : ToolsTrace.Cursor body1c35 origin s 0x1d01) :
    ∃ t, ToolsTrace.Cursor body1c35 origin t 0x1d03 ∧
      gpr t = gpr s ∧
      cond t 4 = ((octet s 0) == 0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1d03
    (test_r8_r8_effect_step 0x100001d01 0xc0 (by decide) (by decide) (by decide))
    (test_r8_r8_effect_exact 0x100001d01 0xc0 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have z : (CoreTransfer.status t).ZF = (((octet s 0) &&& (octet s 0)) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,z,BitVec.and_self]

private theorem at1d03 (h : ToolsTrace.Cursor body1c35 origin s 0x1d03) :
    ∃ t, ToolsTrace.Cursor body1c35 origin t (if cond s 4 then 0x1cb9 else 0x1d05) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 4 then 0x1cb9 else 0x1d05)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001d03) (jcc_rel8_effect_step 0x100001d03 4 0xb4) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001d03) (jcc_rel8_effect_exact 0x100001d03 4 0xb4) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x1cb9 else pcAt 0x1d05) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem finishDrain (h : Binary.Site body1c35 s 0x1cff) :
    ∃ t, ToolsTrace.Cursor body1c35 s t 0x1d05 ∧ gpr t 4 = gpr s 4 ∧ gpr t 5 = gpr s 5 ∧ gpr t 14 = gpr s 14 ∧ gpr t 12 = gpr s 12 ∧ gpr t 15 = gpr s 15 ∧ gpr t 3 = gpr s 3 := by
  obtain ⟨a,pa,ea⟩ := at1cff h.tracked
  obtain ⟨b,pb,eb,f⟩ := at1d01 pa
  obtain ⟨t,pt,et⟩ := at1d03 pb
  have z : octet a 0 = 1 := by rw [octet,ea]; exact setWidth_mergeGPR8 _ _
  rw [f,z] at pt
  exact ⟨t,pt,by rw [et,eb,ea]; exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩⟩

private theorem at1d05 (h : ToolsTrace.Cursor body1c35 origin s 0x1d05)
    (read : DataReadable s (gpr s 5 + (-0x30#64)) 4) :
    ∃ t, ToolsTrace.Cursor body1c35 origin t 0x1d09 ∧
      gpr t = setReg (gpr s) 7 ((memLoad s.external (gpr s 5 + (-0x30#64)) 32).signExtend 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1d09
    (movsxd_r64_m32_effect_step_data 0x100001d05 0x48 (by decide) 7 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))
    (movsxd_r64_m32_effect_exact_data 0x100001d05 0x48 (by decide) 7 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))
    ⟨h.rip,read⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

private theorem at1d09 (h : ToolsTrace.Cursor body1c35 origin s 0x1d09) :
    ∃ t, ToolsTrace.Cursor body1c35 origin t 0x1d0e ∧
      gpr t = setReg (gpr s) 0 (0x5) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1d0e
    (mov_r32_imm32_effect_step 0x100001d09 0xb8 (by decide) 0x5)
    (mov_r32_imm32_effect_exact 0x100001d09 0xb8 (by decide) 0x5)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem parentCloseRead (h : Binary.Site body1c35 s 0x1d05)
    (r0 : DataReadable s (gpr s 5 + (-0x30#64)) 4) :
    ∃ t, ToolsTrace.Cursor body1c35 s t 0x1d0e ∧
      gpr t 4 = gpr s 4 ∧
      gpr t 5 = gpr s 5 ∧
      gpr t 14 = gpr s 14 ∧
      gpr t 12 = gpr s 12 ∧
      gpr t 15 = gpr s 15 ∧
      gpr t 3 = gpr s 3 ∧
      gpr t 0 = 5 ∧
      gpr t 7 = (memLoad s.external (gpr s 5 + (-0x30#64)) 32).signExtend 64 := by
  obtain ⟨a0,p0,e0⟩ := at1d05 h.tracked r0
  obtain ⟨a1,p1,e1⟩ := at1d09 p0
  refine ⟨a1,p1,?_⟩
  simp only [e1,e0,setReg]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end JobChannel.HTTPS.Agent.ProcessResults.Run.DrainLoop
