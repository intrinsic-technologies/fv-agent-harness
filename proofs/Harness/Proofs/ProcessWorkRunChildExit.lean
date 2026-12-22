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

private theorem at219f [DataModel σ] (h : ToolsTrace.Cursor body209a origin s 0x219f)
    (read : DataReadable s (gpr s 5 + (-0xa8#64)) 8) :
    ∃ t, ToolsTrace.Cursor body209a origin t 0x21a6 ∧
      gpr t = setReg (gpr s) 6 ((memLoad s.external (gpr s 5 + (-0xa8#64)) 64)) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x21a6
    (mov_r64_m64_effect_step_data 0x10000219f 0x48 (by decide) 6 (.base 5 (.d32 0xffffff58)) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x10000219f 0x48 (by decide) 6 (.base 5 (.d32 0xffffff58)) (by decide) (by decide) (by decide))
    ⟨h.rip,read⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

private theorem at21a6 [DataModel σ] (h : ToolsTrace.Cursor body209a origin s 0x21a6)
    (read : DataReadable s (gpr s 5 + (-0xa0#64)) 8) :
    ∃ t, ToolsTrace.Cursor body209a origin t 0x21ad ∧
      gpr t = setReg (gpr s) 2 ((memLoad s.external (gpr s 5 + (-0xa0#64)) 64)) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x21ad
    (mov_r64_m64_effect_step_data 0x1000021a6 0x48 (by decide) 2 (.base 5 (.d32 0xffffff60)) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x1000021a6 0x48 (by decide) 2 (.base 5 (.d32 0xffffff60)) (by decide) (by decide) (by decide))
    ⟨h.rip,read⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

private theorem at21ad (h : ToolsTrace.Cursor body209a origin s 0x21ad) :
    ∃ t, ToolsTrace.Cursor body209a origin t 0x21b2 ∧
      gpr t = setReg (gpr s) 7 (0x1) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x21b2
    (mov_r32_imm32_effect_step 0x1000021ad 0xbf (by decide) 0x1)
    (mov_r32_imm32_effect_exact 0x1000021ad 0xbf (by decide) 0x1)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem diagnostic [DataModel σ] (h : Binary.Site body209a s 0x219f)
    (r0 : DataReadable s (gpr s 5 + (-0xa8#64)) 8)
    (r1 : DataReadable s (gpr s 5 + (-0xa0#64)) 8) :
    ∃ t, ToolsTrace.Cursor body209a s t 0x21b2 ∧
      gpr t 7 = 1 ∧
      gpr t 6 = (memLoad s.external (gpr s 5 + (-0xa8#64)) 64) ∧
      gpr t 2 = (memLoad s.external (gpr s 5 + (-0xa0#64)) 64) ∧
      gpr t 4 = gpr s 4 ∧ gpr t 5 = gpr s 5 := by
  obtain ⟨a0,p0,e0⟩ := at219f h.tracked r0
  obtain ⟨a1,p1,e1⟩ := at21a6 p0 (by
    refine DataReadable.of_external_eq ?_ p0.mem
    simp only [e0,setReg]
    exact r1)
  obtain ⟨a2,p2,e2⟩ := at21ad p1
  refine ⟨a2,p2,?_⟩
  simp only [e2,e1,e0,setReg,p0.mem]
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem call21b2 [DataModel σ] [StackModel σ] (h : Binary.Site body209a s 0x21b2)
    (room : DataWritable s (pushAddr s) 8) : ∃ t, ToolsTrace.Pushed s t 0x1030 (pcAt 0x21b7) :=
  ToolsTrace.direct h room 0x1030 0x21b7 0xffffee79 rfl rfl rfl rfl (by decide)

private theorem at21b7 (h : ToolsTrace.Cursor body209a origin s 0x21b7) :
    ∃ t, ToolsTrace.Cursor body209a origin t 0x21bc ∧
      gpr t = setReg (gpr s) 7 (0x7f) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x21bc
    (mov_r32_imm32_effect_step 0x1000021b7 0xbf (by decide) 0x7f)
    (mov_r32_imm32_effect_exact 0x1000021b7 0xbf (by decide) 0x7f)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

private theorem at21bc (h : ToolsTrace.Cursor body209a origin s 0x21bc) :
    ∃ t, ToolsTrace.Cursor body209a origin t 0x21c1 ∧
      gpr t = setReg (gpr s) 0 (0x19) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x21c1
    (mov_r32_imm32_effect_step 0x1000021bc 0xb8 (by decide) 0x19)
    (mov_r32_imm32_effect_exact 0x1000021bc 0xb8 (by decide) 0x19)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem exit127 (h : Binary.Site body209a s 0x21b7) :
    ∃ t, ToolsTrace.Cursor body209a s t 0x21c1 ∧
      gpr t 0 = 25 ∧
      gpr t 7 = 127 := by
  obtain ⟨a0,p0,e0⟩ := at21b7 h.tracked
  obtain ⟨a1,p1,e1⟩ := at21bc p0
  refine ⟨a1,p1,?_⟩
  simp only [e1,e0,setReg]
  exact ⟨rfl,rfl⟩

end Harness.Proofs.ProcessWorkRun.Wire
