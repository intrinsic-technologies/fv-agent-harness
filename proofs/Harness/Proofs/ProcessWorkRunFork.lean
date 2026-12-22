import Harness.Proofs.ToolsEffectsOps
import Harness.Proofs.ProcessToolsTrace

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 32768
set_option maxHeartbeats 3000000

namespace Harness.Proofs.ProcessWorkRun.Fork
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.HTTPS.Agent JobChannel.HTTPS.Agent.ToolsElf
open JobChannel.HTTPS.Agent.ToolsEffects

variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u origin : X86.State σ}

private theorem at1c35 (h : ToolsTrace.Cursor body1c35 origin s 0x1c35) :
    ∃ t, ToolsTrace.Cursor body1c35 origin t 0x1c38 ∧
      gpr t = setReg (gpr s) 15 ((dword s 15 ^^^ dword s 15).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1c38
    (xor_r32_r32_rex_effect_step 0x100001c35 0x45 0xff (by decide) (by decide))
    (xor_r32_r32_rex_effect_exact 0x100001c35 0x45 0xff (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 15) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 15,.flags,.rip]; simp; exact ne) rfl

private theorem at1c38 (h : ToolsTrace.Cursor body1c35 origin s 0x1c38) :
    ∃ t, ToolsTrace.Cursor body1c35 origin t 0x1c3c ∧
      gpr t = setReg (gpr s) 6 ((gpr s 5 + (-0x30#64))) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1c3c
    (lea_r64_effect_step 0x100001c38 0x48 (by decide) 6 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100001c38 0x48 (by decide) 6 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

private theorem at1c3c (h : ToolsTrace.Cursor body1c35 origin s 0x1c3c) :
    ∃ t, ToolsTrace.Cursor body1c35 origin t 0x1c41 ∧
      gpr t = setReg (gpr s) 7 (0x1b) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1c41
    (mov_r32_imm32_effect_step 0x100001c3c 0xbf (by decide) 0x1b)
    (mov_r32_imm32_effect_exact 0x100001c3c 0xbf (by decide) 0x1b)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

private theorem at1c41 (h : ToolsTrace.Cursor body1c35 origin s 0x1c41) :
    ∃ t, ToolsTrace.Cursor body1c35 origin t 0x1c43 ∧
      gpr t = setReg (gpr s) 2 ((dword s 2 ^^^ dword s 2).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1c43
    (xor_r32_r32_effect_step 0x100001c41 0xd2 (by decide))
    (xor_r32_r32_effect_exact 0x100001c41 0xd2 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.flags,.rip]; simp; exact ne) rfl

theorem pipeSetup (h : Binary.Site body1c35 s 0x1c35) :
    ∃ t, ToolsTrace.Cursor body1c35 s t 0x1c43 ∧
      gpr t 15 = 0 ∧
      gpr t 7 = 27 ∧
      gpr t 6 = gpr s 5 + (-48#64) ∧
      gpr t 2 = 0 ∧
      gpr t 4 = gpr s 4 ∧ gpr t 5 = gpr s 5 := by
  obtain ⟨a0,p0,e0⟩ := at1c35 h.tracked
  obtain ⟨a1,p1,e1⟩ := at1c38 p0
  obtain ⟨a2,p2,e2⟩ := at1c3c p1
  obtain ⟨a3,p3,e3⟩ := at1c41 p2
  refine ⟨a3,p3,?_⟩
  simp only [e3,e2,e1,e0,setReg,dword,BitVec.xor_self]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem call1c43 [DataModel σ] [StackModel σ] (h : Binary.Site body1c35 s 0x1c43)
    (room : DataWritable s (pushAddr s) 8) : ∃ t, ToolsTrace.Pushed s t 0x2250 (pcAt 0x1c48) :=
  ToolsTrace.direct h room 0x2250 0x1c48 0x608 rfl rfl rfl rfl (by decide)

private theorem at1c48 (h : ToolsTrace.Cursor body1c35 origin s 0x1c48) :
    ∃ t, ToolsTrace.Cursor body1c35 origin t 0x1c4b ∧
      gpr t = gpr s ∧
      cond t 8 = (gpr s 0).msb := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1c4b
    (test_r64_r64_effect_step 0x100001c48 0x48 0xc0 (by decide) (by decide))
    (test_r64_r64_effect_exact 0x100001c48 0x48 0xc0 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have z : (JobChannel.CoreTransfer.status t).SF = ((gpr s 0) &&& (gpr s 0)).msb := e.flags.2.2.2.2.1
    rw [JobChannel.CoreTransfer.cond,condHolds_8,z,BitVec.and_self]

private theorem at1c4b [DataModel σ] (h : ToolsTrace.Cursor body1c35 origin s 0x1c4b) :
    ∃ t, ToolsTrace.Cursor body1c35 origin t (if cond s 8 then 0x1f1d else 0x1c51) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 8 then 0x1f1d else 0x1c51)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001c4b) (jcc_rel32_effect_step 0x100001c4b 8 0x2cc) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001c4b) (jcc_rel32_effect_exact 0x100001c4b 8 0x2cc) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    h.rip rfl rfl rfl (by change (if cond s 8 then pcAt 0x1f1d else pcAt 0x1c51) = _; cases cond s 8 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem pipeResult [DataModel σ] (h : Binary.Site body1c35 s 0x1c48) :
    ∃ t, ToolsTrace.Cursor body1c35 s t (if (gpr s 0).msb then 0x1f1d else 0x1c51) ∧ gpr t = gpr s := by
  obtain ⟨a,pa,ea,f⟩ := at1c48 h.tracked
  obtain ⟨t,pt,et⟩ := at1c4b pa
  rw [f] at pt
  exact ⟨t,pt,et.trans ea⟩

private theorem at1c51 (h : ToolsTrace.Cursor body1c35 origin s 0x1c51) :
    ∃ t, ToolsTrace.Cursor body1c35 origin t 0x1c56 ∧
      gpr t = setReg (gpr s) 0 (0x16) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1c56
    (mov_r32_imm32_effect_step 0x100001c51 0xb8 (by decide) 0x16)
    (mov_r32_imm32_effect_exact 0x100001c51 0xb8 (by decide) 0x16)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem forkArgs (h : Binary.Site body1c35 s 0x1c51) :
    ∃ t, ToolsTrace.Cursor body1c35 s t 0x1c56 ∧
      gpr t 0 = 22 ∧
      gpr t 4 = gpr s 4 ∧ gpr t 5 = gpr s 5 := by
  obtain ⟨a0,p0,e0⟩ := at1c51 h.tracked
  refine ⟨a0,p0,?_⟩
  simp only [e0,setReg]
  exact ⟨rfl,rfl,rfl⟩

private theorem at1c58 (h : ToolsTrace.Cursor body1c35 origin s 0x1c58) :
    ∃ t, ToolsTrace.Cursor body1c35 origin t 0x1c5b ∧
      gpr t = gpr s ∧
      cond t 4 = ((gpr s 0) == 0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1c5b
    (test_r64_r64_effect_step 0x100001c58 0x48 0xc0 (by decide) (by decide))
    (test_r64_r64_effect_exact 0x100001c58 0x48 0xc0 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have z : (JobChannel.CoreTransfer.status t).ZF = (((gpr s 0) &&& (gpr s 0)) == 0) := e.flags.2.2.2.1
    rw [JobChannel.CoreTransfer.cond,condHolds_4,z,BitVec.and_self]

private theorem at1c5b [DataModel σ] (h : ToolsTrace.Cursor body1c35 origin s 0x1c5b) :
    ∃ t, ToolsTrace.Cursor body1c35 origin t (if cond s 4 then 0x209a else 0x1c61) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 4 then 0x209a else 0x1c61)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001c5b) (jcc_rel32_effect_step 0x100001c5b 4 0x439) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001c5b) (jcc_rel32_effect_exact 0x100001c5b 4 0x439) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x209a else pcAt 0x1c61) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem forkResult [DataModel σ] (h : Binary.Site body1c35 s 0x1c58) :
    ∃ t, ToolsTrace.Cursor body1c35 s t (if ((gpr s 0) == 0) then 0x209a else 0x1c61) ∧ gpr t = gpr s := by
  obtain ⟨a,pa,ea,f⟩ := at1c58 h.tracked
  obtain ⟨t,pt,et⟩ := at1c5b pa
  rw [f] at pt
  exact ⟨t,pt,et.trans ea⟩

private theorem at1c61 (h : ToolsTrace.Cursor body1c35 origin s 0x1c61) :
    ∃ t, ToolsTrace.Cursor body1c35 origin t 0x1c64 ∧
      gpr t = setReg (gpr s) 14 (gpr s 0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1c64
    (mov_r64_r64_effect_step 0x100001c61 0x49 0xc6 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100001c61 0x49 0xc6 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 14) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 14,.rip]; simp; exact ne) rfl

theorem savePid (h : Binary.Site body1c35 s 0x1c61) :
    ∃ t, ToolsTrace.Cursor body1c35 s t 0x1c64 ∧
      gpr t 14 = gpr s 0 ∧
      gpr t 4 = gpr s 4 ∧ gpr t 5 = gpr s 5 := by
  obtain ⟨a0,p0,e0⟩ := at1c61 h.tracked
  refine ⟨a0,p0,?_⟩
  simp only [e0,setReg]
  exact ⟨rfl,rfl,rfl⟩

private theorem at1c64 [DataModel σ] (h : ToolsTrace.Cursor body1c35 origin s 0x1c64)
    (read : DataReadable s (gpr s 5 + (-0x2c#64)) 4) :
    ∃ t, ToolsTrace.Cursor body1c35 origin t 0x1c68 ∧
      gpr t = setReg (gpr s) 7 ((memLoad s.external (gpr s 5 + (-0x2c#64)) 32).signExtend 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1c68
    (movsxd_r64_m32_effect_step_data 0x100001c64 0x48 (by decide) 7 (.base 5 (.d8 0xd4)) (by decide) (by decide) (by decide))
    (movsxd_r64_m32_effect_exact_data 0x100001c64 0x48 (by decide) 7 (.base 5 (.d8 0xd4)) (by decide) (by decide) (by decide))
    ⟨h.rip,read⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

private theorem at1c68 (h : ToolsTrace.Cursor body1c35 origin s 0x1c68) :
    ∃ t, ToolsTrace.Cursor body1c35 origin t 0x1c6d ∧
      gpr t = setReg (gpr s) 0 (0x5) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1c6d
    (mov_r32_imm32_effect_step 0x100001c68 0xb8 (by decide) 0x5)
    (mov_r32_imm32_effect_exact 0x100001c68 0xb8 (by decide) 0x5)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem parentCloseWrite [DataModel σ] (h : Binary.Site body1c35 s 0x1c64)
    (r0 : DataReadable s (gpr s 5 + (-0x2c#64)) 4) :
    ∃ t, ToolsTrace.Cursor body1c35 s t 0x1c6d ∧
      gpr t 0 = 5 ∧
      gpr t 7 = (memLoad s.external (gpr s 5 + (-0x2c#64)) 32).signExtend 64 ∧
      gpr t 4 = gpr s 4 ∧ gpr t 5 = gpr s 5 ∧ gpr t 14 = gpr s 14 := by
  obtain ⟨a0,p0,e0⟩ := at1c64 h.tracked r0
  obtain ⟨a1,p1,e1⟩ := at1c68 p0
  refine ⟨a1,p1,?_⟩
  simp only [e1,e0,setReg]
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

private theorem at1c6f (h : ToolsTrace.Cursor body1c35 origin s 0x1c6f) :
    ∃ t, ToolsTrace.Cursor body1c35 origin t 0x1c72 ∧
      gpr t = gpr s ∧
      cond t 8 = (gpr s 14).msb := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1c72
    (test_r64_r64_effect_step 0x100001c6f 0x4d 0xf6 (by decide) (by decide))
    (test_r64_r64_effect_exact 0x100001c6f 0x4d 0xf6 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have z : (JobChannel.CoreTransfer.status t).SF = ((gpr s 14) &&& (gpr s 14)).msb := e.flags.2.2.2.2.1
    rw [JobChannel.CoreTransfer.cond,condHolds_8,z,BitVec.and_self]

private theorem at1c72 [DataModel σ] (h : ToolsTrace.Cursor body1c35 origin s 0x1c72) :
    ∃ t, ToolsTrace.Cursor body1c35 origin t (if cond s 8 then 0x1fe9 else 0x1c78) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 8 then 0x1fe9 else 0x1c78)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001c72) (jcc_rel32_effect_step 0x100001c72 8 0x371) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001c72) (jcc_rel32_effect_exact 0x100001c72 8 0x371) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    h.rip rfl rfl rfl (by change (if cond s 8 then pcAt 0x1fe9 else pcAt 0x1c78) = _; cases cond s 8 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem forkFailure [DataModel σ] (h : Binary.Site body1c35 s 0x1c6f) :
    ∃ t, ToolsTrace.Cursor body1c35 s t (if (gpr s 14).msb then 0x1fe9 else 0x1c78) ∧ gpr t = gpr s := by
  obtain ⟨a,pa,ea,f⟩ := at1c6f h.tracked
  obtain ⟨t,pt,et⟩ := at1c72 pa
  rw [f] at pt
  exact ⟨t,pt,et.trans ea⟩

private theorem at1fe9 [DataModel σ] (h : ToolsTrace.Cursor body1e7f origin s 0x1fe9)
    (read : DataReadable s (gpr s 5 + (-0x30#64)) 4) :
    ∃ t, ToolsTrace.Cursor body1e7f origin t 0x1fed ∧
      gpr t = setReg (gpr s) 7 ((memLoad s.external (gpr s 5 + (-0x30#64)) 32).signExtend 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1fed
    (movsxd_r64_m32_effect_step_data 0x100001fe9 0x48 (by decide) 7 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))
    (movsxd_r64_m32_effect_exact_data 0x100001fe9 0x48 (by decide) 7 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))
    ⟨h.rip,read⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

private theorem at1fed (h : ToolsTrace.Cursor body1e7f origin s 0x1fed) :
    ∃ t, ToolsTrace.Cursor body1e7f origin t 0x1ff2 ∧
      gpr t = setReg (gpr s) 0 (0x5) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1ff2
    (mov_r32_imm32_effect_step 0x100001fed 0xb8 (by decide) 0x5)
    (mov_r32_imm32_effect_exact 0x100001fed 0xb8 (by decide) 0x5)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem forkErrorClose [DataModel σ] (h : Binary.Site body1e7f s 0x1fe9)
    (r0 : DataReadable s (gpr s 5 + (-0x30#64)) 4) :
    ∃ t, ToolsTrace.Cursor body1e7f s t 0x1ff2 ∧
      gpr t 0 = 5 ∧
      gpr t 7 = (memLoad s.external (gpr s 5 + (-0x30#64)) 32).signExtend 64 ∧
      gpr t 4 = gpr s 4 ∧ gpr t 5 = gpr s 5 ∧ gpr t 14 = gpr s 14 := by
  obtain ⟨a0,p0,e0⟩ := at1fe9 h.tracked r0
  obtain ⟨a1,p1,e1⟩ := at1fed p0
  refine ⟨a1,p1,?_⟩
  simp only [e1,e0,setReg]
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

end Harness.Proofs.ProcessWorkRun.Fork
