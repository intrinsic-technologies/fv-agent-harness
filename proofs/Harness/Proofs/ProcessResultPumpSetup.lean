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

private theorem at1c78 (h : ToolsTrace.Cursor body1c35 origin s 0x1c78) :
    ∃ t, ToolsTrace.Cursor body1c35 origin t 0x1c7a ∧
      gpr t = setReg (gpr s) 3 ((dword s 3 ^^^ dword s 3).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1c7a
    (xor_r32_r32_effect_step 0x100001c78 0xdb (by decide))
    (xor_r32_r32_effect_exact 0x100001c78 0xdb (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 3) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 3,.flags,.rip]; simp; exact ne) rfl

private theorem at1c7a (h : ToolsTrace.Cursor body1c35 origin s 0x1c7a) :
    ∃ t, ToolsTrace.Cursor body1c35 origin t 0x1c81 ∧
      gpr t = setReg (gpr s) 15 (0x100040350) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1c81
    (lea_r64_effect_step 0x100001c7a 0x4c (by decide) 7 (.rip 0x3e6cf) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100001c7a 0x4c (by decide) 7 (.rip 0x3e6cf) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 15) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 15,.rip]; simp; exact ne) rfl

private theorem at1c81 (h : ToolsTrace.Cursor body1c35 origin s 0x1c81) :
    ∃ t, ToolsTrace.Cursor body1c35 origin t 0x1c85 ∧
      gpr t = setReg (gpr s) 12 ((gpr s 5 + (-0x80#64))) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1c85
    (lea_r64_effect_step 0x100001c81 0x4c (by decide) 4 (.base 5 (.d8 0x80)) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100001c81 0x4c (by decide) 4 (.base 5 (.d8 0x80)) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 12) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 12,.rip]; simp; exact ne) rfl

private theorem at1c85 (h : ToolsTrace.Cursor body1c35 origin s 0x1c85) :
    ∃ t, ToolsTrace.Cursor body1c35 origin t 0x1cb9 ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1cb9
    (jmp_rel8_effect_step_data 0x100001c85 0x32 (Nat.lt_of_lt_of_le (by decide) h.wide))
    (jmp_rel8_effect_exact_data 0x100001c85 0x32 (Nat.lt_of_lt_of_le (by decide) h.wide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem parentStart (h : Binary.Site body1c35 s 0x1c78) :
    ∃ t, ToolsTrace.Cursor body1c35 s t 0x1cb9 ∧
      gpr t 4 = gpr s 4 ∧
      gpr t 5 = gpr s 5 ∧
      gpr t 14 = gpr s 14 ∧
      gpr t 3 = 0 ∧
      gpr t 15 = 0x100040350 ∧
      gpr t 12 = gpr s 5 + (-128#64) := by
  obtain ⟨a0,p0,e0⟩ := at1c78 h.tracked
  obtain ⟨a1,p1,e1⟩ := at1c7a p0
  obtain ⟨a2,p2,e2⟩ := at1c81 p1
  obtain ⟨a3,p3,e3⟩ := at1c85 p2
  refine ⟨a3,p3,?_⟩
  simp only [e3,e2,e1,e0,setReg,dword,BitVec.xor_self]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

private theorem at1c90 (h : ToolsTrace.Cursor body1c35 origin s 0x1c90)
    (read : DataReadable s (gpr s 5 + (-0x30#64)) 4) :
    ∃ t, ToolsTrace.Cursor body1c35 origin t 0x1c93 ∧
      gpr t = setReg (gpr s) 0 ((memLoad s.external (gpr s 5 + (-0x30#64)) 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1c93
    (mov_r32_m32_low_effect_step_data 0x100001c90 0 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))
    (mov_r32_m32_low_effect_exact_data 0x100001c90 0 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))
    ⟨h.rip,read⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem pollDescriptor (h : Binary.Site body1c35 s 0x1c90)
    (r0 : DataReadable s (gpr s 5 + (-0x30#64)) 4) :
    ∃ t, ToolsTrace.Cursor body1c35 s t 0x1c93 ∧
      gpr t 4 = gpr s 4 ∧
      gpr t 5 = gpr s 5 ∧
      gpr t 14 = gpr s 14 ∧
      gpr t 12 = gpr s 12 ∧
      gpr t 15 = gpr s 15 ∧
      gpr t 3 = gpr s 3 ∧
      gpr t 0 = (memLoad s.external (gpr s 5 + (-0x30#64)) 32).setWidth 64 := by
  obtain ⟨a0,p0,e0⟩ := at1c90 h.tracked r0
  refine ⟨a0,p0,?_⟩
  simp only [e0,setReg]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem store1c93 (h : Binary.Site body1c35 s 0x1c93)
    (w : DataWritable s (gpr s 5 + (-0x80#64)) 4) :
    ∃ t, ToolsTrace.PutBlock s t 0x1c96 (gpr s 5 + (-0x80#64)) (dword s 0) := by
  refine ToolsTrace.putBlock (n := 32) h 0x1c96 w (dword s 0)
    (mov_m32_r32_low_effect_step_data 0x100001c93 0 (.base 5 (.d8 0x80)) (by decide) (by decide) (by decide))
    (mov_m32_r32_low_effect_exact_data 0x100001c93 0 (.base 5 (.d8 0x80)) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM32R32LowEffect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM32R32LowEffect]) rfl)

theorem store1c96 (h : Binary.Site body1c35 s 0x1c96)
    (w : DataWritable s (gpr s 5 + (-0x7c#64)) 4) :
    ∃ t, ToolsTrace.PutBlock s t 0x1c9d (gpr s 5 + (-0x7c#64)) (1#32) := by
  refine ToolsTrace.putBlock (n := 32) h 0x1c9d w (1#32)
    (mov_m32_imm32_effect_step_data 0x100001c96 (.base 5 (.d8 0x84)) (by decide) (by decide) (by decide) 0x1)
    (mov_m32_imm32_effect_exact_data 0x100001c96 (.base 5 (.d8 0x84)) (by decide) (by decide) (by decide) 0x1)
    ⟨h.rip,w⟩ rfl rfl (by rw [movM32Imm32Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM32Imm32Effect]) rfl)

private theorem at1c9d (h : ToolsTrace.Cursor body1c35 origin s 0x1c9d) :
    ∃ t, ToolsTrace.Cursor body1c35 origin t 0x1ca2 ∧
      gpr t = setReg (gpr s) 6 (0x1) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1ca2
    (mov_r32_imm32_effect_step 0x100001c9d 0xbe (by decide) 0x1)
    (mov_r32_imm32_effect_exact 0x100001c9d 0xbe (by decide) 0x1)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

private theorem at1ca2 (h : ToolsTrace.Cursor body1c35 origin s 0x1ca2) :
    ∃ t, ToolsTrace.Cursor body1c35 origin t 0x1ca7 ∧
      gpr t = setReg (gpr s) 0 (0x1e) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1ca7
    (mov_r32_imm32_effect_step 0x100001ca2 0xb8 (by decide) 0x1e)
    (mov_r32_imm32_effect_exact 0x100001ca2 0xb8 (by decide) 0x1e)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

private theorem at1ca7 (h : ToolsTrace.Cursor body1c35 origin s 0x1ca7) :
    ∃ t, ToolsTrace.Cursor body1c35 origin t 0x1caa ∧
      gpr t = setReg (gpr s) 7 (gpr s 12) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1caa
    (mov_r64_r64_effect_step 0x100001ca7 0x4c 0xe7 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100001ca7 0x4c 0xe7 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

private theorem at1caa (h : ToolsTrace.Cursor body1c35 origin s 0x1caa) :
    ∃ t, ToolsTrace.Cursor body1c35 origin t 0x1cb1 ∧
      gpr t = setReg (gpr s) 2 (0xffffffffffffffff) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1cb1
    (mov_r64_imm32_effect_step 0x100001caa 0x48 0xc2 (by decide) (by decide) (by decide) 0xffffffff)
    (mov_r64_imm32_effect_exact 0x100001caa 0x48 0xc2 (by decide) (by decide) (by decide) 0xffffffff)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem pollArgs (h : Binary.Site body1c35 s 0x1c9d) :
    ∃ t, ToolsTrace.Cursor body1c35 s t 0x1cb1 ∧
      gpr t 4 = gpr s 4 ∧
      gpr t 5 = gpr s 5 ∧
      gpr t 14 = gpr s 14 ∧
      gpr t 12 = gpr s 12 ∧
      gpr t 15 = gpr s 15 ∧
      gpr t 3 = gpr s 3 ∧
      gpr t 0 = 30 ∧
      gpr t 7 = gpr s 12 ∧
      gpr t 6 = 1 ∧
      gpr t 2 = -1 := by
  obtain ⟨a0,p0,e0⟩ := at1c9d h.tracked
  obtain ⟨a1,p1,e1⟩ := at1ca2 p0
  obtain ⟨a2,p2,e2⟩ := at1ca7 p1
  obtain ⟨a3,p3,e3⟩ := at1caa p2
  refine ⟨a3,p3,?_⟩
  simp only [e3,e2,e1,e0,setReg]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

private theorem at1cb9 (h : ToolsTrace.Cursor body1c35 origin s 0x1cb9)
    (read : DataReadable s (gpr s 5 + (-0x30#64)) 4) :
    ∃ t, ToolsTrace.Cursor body1c35 origin t 0x1cbd ∧
      gpr t = setReg (gpr s) 7 ((memLoad s.external (gpr s 5 + (-0x30#64)) 32).signExtend 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1cbd
    (movsxd_r64_m32_effect_step_data 0x100001cb9 0x48 (by decide) 7 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))
    (movsxd_r64_m32_effect_exact_data 0x100001cb9 0x48 (by decide) 7 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))
    ⟨h.rip,read⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

private theorem at1cbd (h : ToolsTrace.Cursor body1c35 origin s 0x1cbd) :
    ∃ t, ToolsTrace.Cursor body1c35 origin t 0x1cc2 ∧
      gpr t = setReg (gpr s) 2 (0x2000) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1cc2
    (mov_r32_imm32_effect_step 0x100001cbd 0xba (by decide) 0x2000)
    (mov_r32_imm32_effect_exact 0x100001cbd 0xba (by decide) 0x2000)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

private theorem at1cc2 (h : ToolsTrace.Cursor body1c35 origin s 0x1cc2) :
    ∃ t, ToolsTrace.Cursor body1c35 origin t 0x1cc5 ∧
      gpr t = setReg (gpr s) 6 (gpr s 15) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1cc5
    (mov_r64_r64_effect_step 0x100001cc2 0x4c 0xfe (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100001cc2 0x4c 0xfe (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

private theorem at1cc5 (h : ToolsTrace.Cursor body1c35 origin s 0x1cc5) :
    ∃ t, ToolsTrace.Cursor body1c35 origin t 0x1cc7 ∧
      gpr t = setReg (gpr s) 0 ((dword s 0 ^^^ dword s 0).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1cc7
    (xor_r32_r32_effect_step 0x100001cc5 0xc0 (by decide))
    (xor_r32_r32_effect_exact 0x100001cc5 0xc0 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem pipeRead (h : Binary.Site body1c35 s 0x1cb9)
    (r0 : DataReadable s (gpr s 5 + (-0x30#64)) 4) :
    ∃ t, ToolsTrace.Cursor body1c35 s t 0x1cc7 ∧
      gpr t 4 = gpr s 4 ∧
      gpr t 5 = gpr s 5 ∧
      gpr t 14 = gpr s 14 ∧
      gpr t 12 = gpr s 12 ∧
      gpr t 15 = gpr s 15 ∧
      gpr t 3 = gpr s 3 ∧
      gpr t 0 = 0 ∧
      gpr t 7 = (memLoad s.external (gpr s 5 + (-0x30#64)) 32).signExtend 64 ∧
      gpr t 6 = gpr s 15 ∧
      gpr t 2 = 8192 := by
  obtain ⟨a0,p0,e0⟩ := at1cb9 h.tracked r0
  obtain ⟨a1,p1,e1⟩ := at1cbd p0
  obtain ⟨a2,p2,e2⟩ := at1cc2 p1
  obtain ⟨a3,p3,e3⟩ := at1cc5 p2
  refine ⟨a3,p3,?_⟩
  simp only [e3,e2,e1,e0,setReg,dword,BitVec.xor_self]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end JobChannel.HTTPS.Agent.ProcessResults.Run.DrainLoop
