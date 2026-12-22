import Harness.Proofs.ToolsEffectsOps
import Harness.Proofs.ProcessToolsTrace

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 32768
set_option maxHeartbeats 3000000

namespace Harness.Proofs.ProcessWorkRun.Wire
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.HTTPS.Agent JobChannel.HTTPS.Agent.ToolsElf
open JobChannel.HTTPS.Agent.ToolsEffects

variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u origin : X86.State σ}

private theorem at20a5 [DataModel σ] (h : ToolsTrace.Cursor body209a origin s 0x20a5)
    (read : DataReadable s (gpr s 5 + (-0x2c#64)) 4) :
    ∃ t, ToolsTrace.Cursor body209a origin t 0x20a9 ∧
      gpr t = setReg (gpr s) 6 ((memLoad s.external (gpr s 5 + (-0x2c#64)) 32).signExtend 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x20a9
    (movsxd_r64_m32_effect_step_data 0x1000020a5 0x48 (by decide) 6 (.base 5 (.d8 0xd4)) (by decide) (by decide) (by decide))
    (movsxd_r64_m32_effect_exact_data 0x1000020a5 0x48 (by decide) 6 (.base 5 (.d8 0xd4)) (by decide) (by decide) (by decide))
    ⟨h.rip,read⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

private theorem at20a9 (h : ToolsTrace.Cursor body209a origin s 0x20a9) :
    ∃ t, ToolsTrace.Cursor body209a origin t 0x20ae ∧
      gpr t = setReg (gpr s) 7 (0x1c) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x20ae
    (mov_r32_imm32_effect_step 0x1000020a9 0xbf (by decide) 0x1c)
    (mov_r32_imm32_effect_exact 0x1000020a9 0xbf (by decide) 0x1c)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

private theorem at20ae (h : ToolsTrace.Cursor body209a origin s 0x20ae) :
    ∃ t, ToolsTrace.Cursor body209a origin t 0x20b3 ∧
      gpr t = setReg (gpr s) 2 (0x1) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x20b3
    (mov_r32_imm32_effect_step 0x1000020ae 0xba (by decide) 0x1)
    (mov_r32_imm32_effect_exact 0x1000020ae 0xba (by decide) 0x1)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem dupStdout [DataModel σ] (h : Binary.Site body209a s 0x20a5)
    (r0 : DataReadable s (gpr s 5 + (-0x2c#64)) 4) :
    ∃ t, ToolsTrace.Cursor body209a s t 0x20b3 ∧
      gpr t 7 = 28 ∧
      gpr t 6 = (memLoad s.external (gpr s 5 + (-0x2c#64)) 32).signExtend 64 ∧
      gpr t 2 = 1 ∧
      gpr t 4 = gpr s 4 ∧ gpr t 5 = gpr s 5 := by
  obtain ⟨a0,p0,e0⟩ := at20a5 h.tracked r0
  obtain ⟨a1,p1,e1⟩ := at20a9 p0
  obtain ⟨a2,p2,e2⟩ := at20ae p1
  refine ⟨a2,p2,?_⟩
  simp only [e2,e1,e0,setReg]
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem call20b3 [DataModel σ] [StackModel σ] (h : Binary.Site body209a s 0x20b3)
    (room : DataWritable s (pushAddr s) 8) : ∃ t, ToolsTrace.Pushed s t 0x2250 (pcAt 0x20b8) :=
  ToolsTrace.direct h room 0x2250 0x20b8 0x198 rfl rfl rfl rfl (by decide)

private theorem at20bd [DataModel σ] (h : ToolsTrace.Cursor body209a origin s 0x20bd)
    (read : DataReadable s (gpr s 5 + (-0x2c#64)) 4) :
    ∃ t, ToolsTrace.Cursor body209a origin t 0x20c1 ∧
      gpr t = setReg (gpr s) 6 ((memLoad s.external (gpr s 5 + (-0x2c#64)) 32).signExtend 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x20c1
    (movsxd_r64_m32_effect_step_data 0x1000020bd 0x48 (by decide) 6 (.base 5 (.d8 0xd4)) (by decide) (by decide) (by decide))
    (movsxd_r64_m32_effect_exact_data 0x1000020bd 0x48 (by decide) 6 (.base 5 (.d8 0xd4)) (by decide) (by decide) (by decide))
    ⟨h.rip,read⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

private theorem at20c1 (h : ToolsTrace.Cursor body209a origin s 0x20c1) :
    ∃ t, ToolsTrace.Cursor body209a origin t 0x20c6 ∧
      gpr t = setReg (gpr s) 7 (0x1c) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x20c6
    (mov_r32_imm32_effect_step 0x1000020c1 0xbf (by decide) 0x1c)
    (mov_r32_imm32_effect_exact 0x1000020c1 0xbf (by decide) 0x1c)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

private theorem at20c6 (h : ToolsTrace.Cursor body209a origin s 0x20c6) :
    ∃ t, ToolsTrace.Cursor body209a origin t 0x20cb ∧
      gpr t = setReg (gpr s) 2 (0x2) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x20cb
    (mov_r32_imm32_effect_step 0x1000020c6 0xba (by decide) 0x2)
    (mov_r32_imm32_effect_exact 0x1000020c6 0xba (by decide) 0x2)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem dupStderr [DataModel σ] (h : Binary.Site body209a s 0x20bd)
    (r0 : DataReadable s (gpr s 5 + (-0x2c#64)) 4) :
    ∃ t, ToolsTrace.Cursor body209a s t 0x20cb ∧
      gpr t 7 = 28 ∧
      gpr t 6 = (memLoad s.external (gpr s 5 + (-0x2c#64)) 32).signExtend 64 ∧
      gpr t 2 = 2 ∧
      gpr t 4 = gpr s 4 ∧ gpr t 5 = gpr s 5 := by
  obtain ⟨a0,p0,e0⟩ := at20bd h.tracked r0
  obtain ⟨a1,p1,e1⟩ := at20c1 p0
  obtain ⟨a2,p2,e2⟩ := at20c6 p1
  refine ⟨a2,p2,?_⟩
  simp only [e2,e1,e0,setReg]
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem call20cb [DataModel σ] [StackModel σ] (h : Binary.Site body209a s 0x20cb)
    (room : DataWritable s (pushAddr s) 8) : ∃ t, ToolsTrace.Pushed s t 0x2250 (pcAt 0x20d0) :=
  ToolsTrace.direct h room 0x2250 0x20d0 0x180 rfl rfl rfl rfl (by decide)

private theorem at20b8 (h : ToolsTrace.Cursor body209a origin s 0x20b8) :
    ∃ t, ToolsTrace.Cursor body209a origin t 0x20bb ∧
      gpr t = gpr s ∧
      cond t 8 = (gpr s 0).msb := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x20bb
    (test_r64_r64_effect_step 0x1000020b8 0x48 0xc0 (by decide) (by decide))
    (test_r64_r64_effect_exact 0x1000020b8 0x48 0xc0 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have z : (JobChannel.CoreTransfer.status t).SF = ((gpr s 0) &&& (gpr s 0)).msb := e.flags.2.2.2.2.1
    rw [JobChannel.CoreTransfer.cond,condHolds_8,z,BitVec.and_self]

private theorem at20bb [DataModel σ] (h : ToolsTrace.Cursor body209a origin s 0x20bb) :
    ∃ t, ToolsTrace.Cursor body209a origin t (if cond s 8 then 0x20d5 else 0x20bd) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 8 then 0x20d5 else 0x20bd)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000020bb) (jcc_rel8_effect_step 0x1000020bb 8 0x18) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000020bb) (jcc_rel8_effect_exact 0x1000020bb 8 0x18) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    h.rip rfl rfl rfl (by change (if cond s 8 then pcAt 0x20d5 else pcAt 0x20bd) = _; cases cond s 8 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem dupStdoutFailure [DataModel σ] (h : Binary.Site body209a s 0x20b8) :
    ∃ t, ToolsTrace.Cursor body209a s t (if (gpr s 0).msb then 0x20d5 else 0x20bd) ∧ gpr t = gpr s := by
  obtain ⟨a,pa,ea,f⟩ := at20b8 h.tracked
  obtain ⟨t,pt,et⟩ := at20bb pa
  rw [f] at pt
  exact ⟨t,pt,et.trans ea⟩

private theorem at20d0 (h : ToolsTrace.Cursor body209a origin s 0x20d0) :
    ∃ t, ToolsTrace.Cursor body209a origin t 0x20d3 ∧
      gpr t = gpr s ∧
      cond t 9 = !(gpr s 0).msb := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x20d3
    (test_r64_r64_effect_step 0x1000020d0 0x48 0xc0 (by decide) (by decide))
    (test_r64_r64_effect_exact 0x1000020d0 0x48 0xc0 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have z : (JobChannel.CoreTransfer.status t).SF = ((gpr s 0) &&& (gpr s 0)).msb := e.flags.2.2.2.2.1
    rw [JobChannel.CoreTransfer.cond,condHolds_9,z,BitVec.and_self]

private theorem at20d3 [DataModel σ] (h : ToolsTrace.Cursor body209a origin s 0x20d3) :
    ∃ t, ToolsTrace.Cursor body209a origin t (if cond s 9 then 0x20e3 else 0x20d5) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 9 then 0x20e3 else 0x20d5)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000020d3) (jcc_rel8_effect_step 0x1000020d3 9 0xe) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000020d3) (jcc_rel8_effect_exact 0x1000020d3 9 0xe) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    h.rip rfl rfl rfl (by change (if cond s 9 then pcAt 0x20e3 else pcAt 0x20d5) = _; cases cond s 9 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem dupStderrSuccess [DataModel σ] (h : Binary.Site body209a s 0x20d0) :
    ∃ t, ToolsTrace.Cursor body209a s t (if !(gpr s 0).msb then 0x20e3 else 0x20d5) ∧ gpr t = gpr s := by
  obtain ⟨a,pa,ea,f⟩ := at20d0 h.tracked
  obtain ⟨t,pt,et⟩ := at20d3 pa
  rw [f] at pt
  exact ⟨t,pt,et.trans ea⟩

private theorem at20d5 (h : ToolsTrace.Cursor body209a origin s 0x20d5) :
    ∃ t, ToolsTrace.Cursor body209a origin t 0x20da ∧
      gpr t = setReg (gpr s) 7 (0x7e) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x20da
    (mov_r32_imm32_effect_step 0x1000020d5 0xbf (by decide) 0x7e)
    (mov_r32_imm32_effect_exact 0x1000020d5 0xbf (by decide) 0x7e)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

private theorem at20da (h : ToolsTrace.Cursor body209a origin s 0x20da) :
    ∃ t, ToolsTrace.Cursor body209a origin t 0x20df ∧
      gpr t = setReg (gpr s) 0 (0x19) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x20df
    (mov_r32_imm32_effect_step 0x1000020da 0xb8 (by decide) 0x19)
    (mov_r32_imm32_effect_exact 0x1000020da 0xb8 (by decide) 0x19)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem exit126 (h : Binary.Site body209a s 0x20d5) :
    ∃ t, ToolsTrace.Cursor body209a s t 0x20df ∧
      gpr t 0 = 25 ∧
      gpr t 7 = 126 := by
  obtain ⟨a0,p0,e0⟩ := at20d5 h.tracked
  obtain ⟨a1,p1,e1⟩ := at20da p0
  refine ⟨a1,p1,?_⟩
  simp only [e1,e0,setReg]
  exact ⟨rfl,rfl⟩

private theorem at20e3 [DataModel σ] (h : ToolsTrace.Cursor body209a origin s 0x20e3)
    (read : DataReadable s (gpr s 5 + (-0x2c#64)) 4) :
    ∃ t, ToolsTrace.Cursor body209a origin t 0x20e6 ∧
      gpr t = setReg (gpr s) 7 ((memLoad s.external (gpr s 5 + (-0x2c#64)) 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x20e6
    (mov_r32_m32_low_effect_step_data 0x1000020e3 7 (.base 5 (.d8 0xd4)) (by decide) (by decide) (by decide))
    (mov_r32_m32_low_effect_exact_data 0x1000020e3 7 (.base 5 (.d8 0xd4)) (by decide) (by decide) (by decide))
    ⟨h.rip,read⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem writerNumber [DataModel σ] (h : Binary.Site body209a s 0x20e3)
    (r0 : DataReadable s (gpr s 5 + (-0x2c#64)) 4) :
    ∃ t, ToolsTrace.Cursor body209a s t 0x20e6 ∧
      gpr t 7 = (memLoad s.external (gpr s 5 + (-0x2c#64)) 32).setWidth 64 ∧
      gpr t 4 = gpr s 4 ∧ gpr t 5 = gpr s 5 := by
  obtain ⟨a0,p0,e0⟩ := at20e3 h.tracked r0
  refine ⟨a0,p0,?_⟩
  simp only [e0,setReg]
  exact ⟨rfl,rfl,rfl⟩

private theorem at20e6 (h : ToolsTrace.Cursor body209a origin s 0x20e6) :
    ∃ t, ToolsTrace.Cursor body209a origin t 0x20e9 ∧
      gpr t = gpr s ∧
      cond t 12 = decide ((dword s 7).toInt < (0x3#32).toInt) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x20e9
    (cmp_r32_imm8_effect_step 0x1000020e6 0xff 0x3 (by decide) (by decide))
    (cmp_r32_imm8_effect_exact 0x1000020e6 0xff 0x3 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : JobChannel.CoreTransfer.status t = cmpSpec (dword s 7) (0x3#32) := sameFlags e.flags
    rw [JobChannel.CoreTransfer.cond,condHolds_12,f,Refine.cmpSpec_lt]

private theorem at20e9 [DataModel σ] (h : ToolsTrace.Cursor body209a origin s 0x20e9) :
    ∃ t, ToolsTrace.Cursor body209a origin t (if cond s 12 then 0x20f2 else 0x20eb) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 12 then 0x20f2 else 0x20eb)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000020e9) (jcc_rel8_effect_step 0x1000020e9 12 0x7) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000020e9) (jcc_rel8_effect_exact 0x1000020e9 12 0x7) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    h.rip rfl rfl rfl (by change (if cond s 12 then pcAt 0x20f2 else pcAt 0x20eb) = _; cases cond s 12 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem skipClose [DataModel σ] (h : Binary.Site body209a s 0x20e6) :
    ∃ t, ToolsTrace.Cursor body209a s t (if decide ((dword s 7).toInt < (0x3#32).toInt) then 0x20f2 else 0x20eb) ∧ gpr t = gpr s := by
  obtain ⟨a,pa,ea,f⟩ := at20e6 h.tracked
  obtain ⟨t,pt,et⟩ := at20e9 pa
  rw [f] at pt
  exact ⟨t,pt,et.trans ea⟩

private theorem at20eb (h : ToolsTrace.Cursor body209a origin s 0x20eb) :
    ∃ t, ToolsTrace.Cursor body209a origin t 0x20f0 ∧
      gpr t = setReg (gpr s) 0 (0x5) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x20f0
    (mov_r32_imm32_effect_step 0x1000020eb 0xb8 (by decide) 0x5)
    (mov_r32_imm32_effect_exact 0x1000020eb 0xb8 (by decide) 0x5)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem childCloseWrite (h : Binary.Site body209a s 0x20eb) :
    ∃ t, ToolsTrace.Cursor body209a s t 0x20f0 ∧
      gpr t 0 = 5 ∧
      gpr t 7 = gpr s 7 ∧
      gpr t 4 = gpr s 4 ∧ gpr t 5 = gpr s 5 := by
  obtain ⟨a0,p0,e0⟩ := at20eb h.tracked
  refine ⟨a0,p0,?_⟩
  simp only [e0,setReg]
  exact ⟨rfl,rfl,rfl,rfl⟩

end Harness.Proofs.ProcessWorkRun.Wire
