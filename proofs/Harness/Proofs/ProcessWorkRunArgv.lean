import Harness.Proofs.ToolsEffectsOps
import Harness.Proofs.ProcessToolsTrace

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 32768
set_option maxHeartbeats 3000000

namespace Harness.Proofs.ProcessWorkRun.Argv
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.HTTPS.Agent JobChannel.HTTPS.Agent.ToolsElf
open JobChannel.HTTPS.Agent.ToolsEffects

variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u origin : X86.State σ}

private theorem at20f2 [DataModel σ] (h : ToolsTrace.Cursor body209a origin s 0x20f2)
    (read : DataReadable s 0x10000c0b0 8) :
    ∃ t, ToolsTrace.Cursor body209a origin t 0x20f9 ∧
      gpr t = setReg (gpr s) 0 ((memLoad s.external 0x10000c0b0 64)) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x20f9
    (mov_r64_m64_effect_step_data 0x1000020f2 0x48 (by decide) 0 (.rip 0x9fb7) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x1000020f2 0x48 (by decide) 0 (.rip 0x9fb7) (by decide) (by decide) (by decide))
    ⟨h.rip,read⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem nullArg [DataModel σ] (h : Binary.Site body209a s 0x20f2)
    (r0 : DataReadable s 0x10000c0b0 8) :
    ∃ t, ToolsTrace.Cursor body209a s t 0x20f9 ∧
      gpr t 0 = (memLoad s.external 0x10000c0b0 64) ∧
      gpr t 4 = gpr s 4 ∧ gpr t 5 = gpr s 5 := by
  obtain ⟨a0,p0,e0⟩ := at20f2 h.tracked r0
  refine ⟨a0,p0,?_⟩
  simp only [e0,setReg]
  exact ⟨rfl,rfl,rfl⟩

theorem store20f9 [DataModel σ] (h : Binary.Site body209a s 0x20f9)
    (w : DataWritable s (gpr s 5 + (-0xb0#64)) 8) :
    ∃ t, ToolsTrace.PutBlock s t 0x2100 (gpr s 5 + (-0xb0#64)) (gpr s 0) := by
  refine ToolsTrace.putBlock (n := 64) h 0x2100 w (gpr s 0)
    (mov_m64_r64_effect_step_data 0x1000020f9 0x48 (by decide) 0 (.base 5 (.d32 0xffffff50)) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x1000020f9 0x48 (by decide) 0 (.base 5 (.d32 0xffffff50)) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM64R64Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM64R64Effect]) rfl)

private theorem at2100 [DataModel σ] (h : ToolsTrace.Cursor body209a origin s 0x2100)
    (read : DataReadable s 0x10000c0a8 8) :
    ∃ t, ToolsTrace.Cursor body209a origin t 0x2107 ∧
      gpr t = setReg (gpr s) 0 ((memLoad s.external 0x10000c0a8 64)) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x2107
    (mov_r64_m64_effect_step_data 0x100002100 0x48 (by decide) 0 (.rip 0x9fa1) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x100002100 0x48 (by decide) 0 (.rip 0x9fa1) (by decide) (by decide) (by decide))
    ⟨h.rip,read⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem pathArg [DataModel σ] (h : Binary.Site body209a s 0x2100)
    (r0 : DataReadable s 0x10000c0a8 8) :
    ∃ t, ToolsTrace.Cursor body209a s t 0x2107 ∧
      gpr t 0 = (memLoad s.external 0x10000c0a8 64) ∧
      gpr t 4 = gpr s 4 ∧ gpr t 5 = gpr s 5 := by
  obtain ⟨a0,p0,e0⟩ := at2100 h.tracked r0
  refine ⟨a0,p0,?_⟩
  simp only [e0,setReg]
  exact ⟨rfl,rfl,rfl⟩

theorem store2107 [DataModel σ] (h : Binary.Site body209a s 0x2107)
    (w : DataWritable s (gpr s 5 + (-0xb8#64)) 8) :
    ∃ t, ToolsTrace.PutBlock s t 0x210e (gpr s 5 + (-0xb8#64)) (gpr s 0) := by
  refine ToolsTrace.putBlock (n := 64) h 0x210e w (gpr s 0)
    (mov_m64_r64_effect_step_data 0x100002107 0x48 (by decide) 0 (.base 5 (.d32 0xffffff48)) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x100002107 0x48 (by decide) 0 (.base 5 (.d32 0xffffff48)) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM64R64Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM64R64Effect]) rfl)

private theorem at210e [DataModel σ] (h : ToolsTrace.Cursor body209a origin s 0x210e)
    (read : DataReadable s 0x10000c0a0 8) :
    ∃ t, ToolsTrace.Cursor body209a origin t 0x2115 ∧
      gpr t = setReg (gpr s) 0 ((memLoad s.external 0x10000c0a0 64)) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x2115
    (mov_r64_m64_effect_step_data 0x10000210e 0x48 (by decide) 0 (.rip 0x9f8b) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x10000210e 0x48 (by decide) 0 (.rip 0x9f8b) (by decide) (by decide) (by decide))
    ⟨h.rip,read⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem compilerArg [DataModel σ] (h : Binary.Site body209a s 0x210e)
    (r0 : DataReadable s 0x10000c0a0 8) :
    ∃ t, ToolsTrace.Cursor body209a s t 0x2115 ∧
      gpr t 0 = (memLoad s.external 0x10000c0a0 64) ∧
      gpr t 4 = gpr s 4 ∧ gpr t 5 = gpr s 5 := by
  obtain ⟨a0,p0,e0⟩ := at210e h.tracked r0
  refine ⟨a0,p0,?_⟩
  simp only [e0,setReg]
  exact ⟨rfl,rfl,rfl⟩

theorem store2115 [DataModel σ] (h : Binary.Site body209a s 0x2115)
    (w : DataWritable s (gpr s 5 + (-0xc0#64)) 8) :
    ∃ t, ToolsTrace.PutBlock s t 0x211c (gpr s 5 + (-0xc0#64)) (gpr s 0) := by
  refine ToolsTrace.putBlock (n := 64) h 0x211c w (gpr s 0)
    (mov_m64_r64_effect_step_data 0x100002115 0x48 (by decide) 0 (.base 5 (.d32 0xffffff40)) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x100002115 0x48 (by decide) 0 (.base 5 (.d32 0xffffff40)) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM64R64Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM64R64Effect]) rfl)

theorem store211c [DataModel σ] (h : Binary.Site body209a s 0x211c)
    (w : DataWritable s (gpr s 5 + (-0x88#64)) 8) :
    ∃ t, ToolsTrace.PutBlock s t 0x2127 (gpr s 5 + (-0x88#64)) (0#64) := by
  refine ToolsTrace.putBlock (n := 64) h 0x2127 w (0#64)
    (mov_m64_imm32_effect_step_data 0x10000211c 0x48 (by decide) (.base 5 (.d32 0xffffff78)) (by decide) (by decide) (by decide) 0x0)
    (mov_m64_imm32_effect_exact_data 0x10000211c 0x48 (by decide) (.base 5 (.d32 0xffffff78)) (by decide) (by decide) (by decide) 0x0)
    ⟨h.rip,w⟩ rfl rfl (by rw [movM64Imm32Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM64Imm32Effect]) rfl)

private theorem at2127 (h : ToolsTrace.Cursor body209a origin s 0x2127) :
    ∃ t, ToolsTrace.Cursor body209a origin t 0x212e ∧
      gpr t = setReg (gpr s) 7 (0x10000317f) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x212e
    (lea_r64_effect_step 0x100002127 0x48 (by decide) 7 (.rip 0x1051) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100002127 0x48 (by decide) 7 (.rip 0x1051) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

private theorem at212e (h : ToolsTrace.Cursor body209a origin s 0x212e) :
    ∃ t, ToolsTrace.Cursor body209a origin t 0x2135 ∧
      gpr t = setReg (gpr s) 6 ((gpr s 5 + (-0xc0#64))) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x2135
    (lea_r64_effect_step 0x10000212e 0x48 (by decide) 6 (.base 5 (.d32 0xffffff40)) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x10000212e 0x48 (by decide) 6 (.base 5 (.d32 0xffffff40)) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

private theorem at2135 (h : ToolsTrace.Cursor body209a origin s 0x2135) :
    ∃ t, ToolsTrace.Cursor body209a origin t 0x213c ∧
      gpr t = setReg (gpr s) 2 ((gpr s 5 + (-0x88#64))) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x213c
    (lea_r64_effect_step 0x100002135 0x48 (by decide) 2 (.base 5 (.d32 0xffffff78)) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100002135 0x48 (by decide) 2 (.base 5 (.d32 0xffffff78)) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

private theorem at213c (h : ToolsTrace.Cursor body209a origin s 0x213c) :
    ∃ t, ToolsTrace.Cursor body209a origin t 0x2141 ∧
      gpr t = setReg (gpr s) 0 (0x17) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x2141
    (mov_r32_imm32_effect_step 0x10000213c 0xb8 (by decide) 0x17)
    (mov_r32_imm32_effect_exact 0x10000213c 0xb8 (by decide) 0x17)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem execveArgs (h : Binary.Site body209a s 0x2127) :
    ∃ t, ToolsTrace.Cursor body209a s t 0x2141 ∧
      gpr t 0 = 23 ∧
      gpr t 7 = 0x10000317f ∧
      gpr t 6 = gpr s 5 + (-192#64) ∧
      gpr t 2 = gpr s 5 + (-136#64) ∧
      gpr t 4 = gpr s 4 ∧ gpr t 5 = gpr s 5 := by
  obtain ⟨a0,p0,e0⟩ := at2127 h.tracked
  obtain ⟨a1,p1,e1⟩ := at212e p0
  obtain ⟨a2,p2,e2⟩ := at2135 p1
  obtain ⟨a3,p3,e3⟩ := at213c p2
  refine ⟨a3,p3,?_⟩
  simp only [e3,e2,e1,e0,setReg]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

end Harness.Proofs.ProcessWorkRun.Argv
