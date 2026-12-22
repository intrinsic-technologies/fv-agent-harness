import Harness.Proofs.ToolsEffectsOps
import Harness.Proofs.ProcessToolsTrace

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 32768
set_option maxHeartbeats 3000000

namespace Harness.Proofs.ProcessWorkRun.Diagnostic
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.HTTPS.Agent JobChannel.HTTPS.Agent.ToolsElf
open JobChannel.HTTPS.Agent.ToolsEffects

variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u origin : X86.State σ}

private theorem at2143 (h : ToolsTrace.Cursor body209a origin s 0x2143) :
    ∃ t, ToolsTrace.Cursor body209a origin t 0x2146 ∧
      gpr t = setReg (gpr s) 3 (gpr s 0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x2146
    (mov_r64_r64_effect_step 0x100002143 0x48 0xc3 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100002143 0x48 0xc3 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 3) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 3,.rip]; simp; exact ne) rfl

private theorem at2146 (h : ToolsTrace.Cursor body209a origin s 0x2146) :
    ∃ t, ToolsTrace.Cursor body209a origin t 0x214a ∧
      gpr t = setReg (gpr s) 0 (gpr s 5 + (-0x80#64)) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x214a
    (lea_r64_effect_step 0x100002146 0x48 (by decide) 0 (.base 5 (.d8 0x80)) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100002146 0x48 (by decide) 0 (.base 5 (.d8 0x80)) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 0) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem base (h : Binary.Site body209a s 0x2143) :
    ∃ t, ToolsTrace.Cursor body209a s t 0x214a ∧
      gpr t 3 = gpr s 0 ∧
      gpr t 0 = gpr s 5 + (-0x80#64) ∧
      gpr t 4 = gpr s 4 ∧
      gpr t 5 = gpr s 5 := by
  obtain ⟨a0,p0,e0⟩ := at2143 h.tracked
  obtain ⟨a1,p1,e1⟩ := at2146 p0
  refine ⟨a1,p1,?_⟩
  simp only [e1,e0,setReg]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem store214a [DataModel σ] (h : Binary.Site body209a s 0x214a)
    (w : DataWritable s (gpr s 5 + (-0xa8#64)) 8) :
    ∃ t, ToolsTrace.PutBlock s t 0x2151 (gpr s 5 + (-0xa8#64)) (gpr s 0) := by
  refine ToolsTrace.putBlock (n := 64) h 0x2151 w (gpr s 0)
    (mov_m64_r64_effect_step_data 0x10000214a 0x48 (by decide) 0 (.base 5 (.d32 0xffffff58)) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x10000214a 0x48 (by decide) 0 (.base 5 (.d32 0xffffff58)) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM64R64Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM64R64Effect]) rfl)

theorem store2151 [DataModel σ] (h : Binary.Site body209a s 0x2151)
    (w : DataWritable s (gpr s 5 + (-0xa0#64)) 8) :
    ∃ t, ToolsTrace.PutBlock s t 0x215c (gpr s 5 + (-0xa0#64)) (0#64) := by
  refine ToolsTrace.putBlock (n := 64) h 0x215c w (0#64)
    (mov_m64_imm32_effect_step_data 0x100002151 0x48 (by decide) (.base 5 (.d32 0xffffff60)) (by decide) (by decide) (by decide) 0x0)
    (mov_m64_imm32_effect_exact_data 0x100002151 0x48 (by decide) (.base 5 (.d32 0xffffff60)) (by decide) (by decide) (by decide) 0x0)
    ⟨h.rip,w⟩ rfl rfl (by rw [movM64Imm32Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM64Imm32Effect]) rfl)

theorem store215c [DataModel σ] (h : Binary.Site body209a s 0x215c)
    (w : DataWritable s (gpr s 5 + (-0x98#64)) 8) :
    ∃ t, ToolsTrace.PutBlock s t 0x2167 (gpr s 5 + (-0x98#64)) (64#64) := by
  refine ToolsTrace.putBlock (n := 64) h 0x2167 w (64#64)
    (mov_m64_imm32_effect_step_data 0x10000215c 0x48 (by decide) (.base 5 (.d32 0xffffff68)) (by decide) (by decide) (by decide) 0x40)
    (mov_m64_imm32_effect_exact_data 0x10000215c 0x48 (by decide) (.base 5 (.d32 0xffffff68)) (by decide) (by decide) (by decide) 0x40)
    ⟨h.rip,w⟩ rfl rfl (by rw [movM64Imm32Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM64Imm32Effect]) rfl)

theorem store2167 [DataModel σ] (h : Binary.Site body209a s 0x2167)
    (w : DataWritable s (gpr s 5 + (-0x90#64)) 4) :
    ∃ t, ToolsTrace.PutBlock s t 0x2171 (gpr s 5 + (-0x90#64)) (0#32) := by
  refine ToolsTrace.putBlock (n := 32) h 0x2171 w (0#32)
    (mov_m32_imm32_effect_step_data 0x100002167 (.base 5 (.d32 0xffffff70)) (by decide) (by decide) (by decide) 0x0)
    (mov_m32_imm32_effect_exact_data 0x100002167 (.base 5 (.d32 0xffffff70)) (by decide) (by decide) (by decide) 0x0)
    ⟨h.rip,w⟩ rfl rfl (by rw [movM32Imm32Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM32Imm32Effect]) rfl)

private theorem at2171 (h : ToolsTrace.Cursor body209a origin s 0x2171) :
    ∃ t, ToolsTrace.Cursor body209a origin t 0x2178 ∧
      gpr t = setReg (gpr s) 6 (0x1000032b3) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x2178
    (lea_r64_effect_step 0x100002171 0x48 (by decide) 6 (.rip 0x113b) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100002171 0x48 (by decide) 6 (.rip 0x113b) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 6) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

private theorem at2178 (h : ToolsTrace.Cursor body209a origin s 0x2178) :
    ∃ t, ToolsTrace.Cursor body209a origin t 0x217f ∧
      gpr t = setReg (gpr s) 14 (gpr s 5 + (-0xa8#64)) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x217f
    (lea_r64_effect_step 0x100002178 0x4c (by decide) 6 (.base 5 (.d32 0xffffff58)) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100002178 0x4c (by decide) 6 (.base 5 (.d32 0xffffff58)) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 14) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 14,.rip]; simp; exact ne) rfl

private theorem at217f (h : ToolsTrace.Cursor body209a origin s 0x217f) :
    ∃ t, ToolsTrace.Cursor body209a origin t 0x2182 ∧
      gpr t = setReg (gpr s) 7 (gpr s 14) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x2182
    (mov_r64_r64_effect_step 0x10000217f 0x4c 0xf7 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x10000217f 0x4c 0xf7 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 7) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem textArgs (h : Binary.Site body209a s 0x2171) :
    ∃ t, ToolsTrace.Cursor body209a s t 0x2182 ∧
      gpr t 6 = 0x1000032b3 ∧
      gpr t 14 = gpr s 5 + (-0xa8#64) ∧
      gpr t 7 = gpr s 5 + (-0xa8#64) ∧
      gpr t 3 = gpr s 3 ∧
      gpr t 4 = gpr s 4 ∧
      gpr t 5 = gpr s 5 := by
  obtain ⟨a0,p0,e0⟩ := at2171 h.tracked
  obtain ⟨a1,p1,e1⟩ := at2178 p0
  obtain ⟨a2,p2,e2⟩ := at217f p1
  refine ⟨a2,p2,?_⟩
  simp only [e2,e1,e0,setReg]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem call2182 [DataModel σ] [StackModel σ] (h : Binary.Site body209a s 0x2182)
    (room : DataWritable s (pushAddr s) 8) : ∃ t, ToolsTrace.Pushed s t 0x1190 (pcAt 0x2187) :=
  ToolsTrace.direct h room 0x1190 0x2187 0xfffff009 rfl rfl rfl rfl (by decide)

private theorem at2187 (h : ToolsTrace.Cursor body209a origin s 0x2187) :
    ∃ t, ToolsTrace.Cursor body209a origin t 0x218a ∧
      gpr t = setReg (gpr s) 7 (gpr s 14) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x218a
    (mov_r64_r64_effect_step 0x100002187 0x4c 0xf7 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100002187 0x4c 0xf7 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 7) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

private theorem at218a (h : ToolsTrace.Cursor body209a origin s 0x218a) :
    ∃ t, ToolsTrace.Cursor body209a origin t 0x218d ∧
      gpr t = setReg (gpr s) 6 (gpr s 3) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x218d
    (mov_r64_r64_effect_step 0x10000218a 0x48 0xde (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x10000218a 0x48 0xde (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 6) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem numberArgs (h : Binary.Site body209a s 0x2187) :
    ∃ t, ToolsTrace.Cursor body209a s t 0x218d ∧
      gpr t 7 = gpr s 14 ∧
      gpr t 6 = gpr s 3 ∧
      gpr t 14 = gpr s 14 ∧
      gpr t 4 = gpr s 4 ∧
      gpr t 5 = gpr s 5 := by
  obtain ⟨a0,p0,e0⟩ := at2187 h.tracked
  obtain ⟨a1,p1,e1⟩ := at218a p0
  refine ⟨a1,p1,?_⟩
  simp only [e1,e0,setReg]
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem call218d [DataModel σ] [StackModel σ] (h : Binary.Site body209a s 0x218d)
    (room : DataWritable s (pushAddr s) 8) : ∃ t, ToolsTrace.Pushed s t 0x1330 (pcAt 0x2192) :=
  ToolsTrace.direct h room 0x1330 0x2192 0xfffff19e rfl rfl rfl rfl (by decide)

private theorem at2192 (h : ToolsTrace.Cursor body209a origin s 0x2192) :
    ∃ t, ToolsTrace.Cursor body209a origin t 0x2195 ∧
      gpr t = setReg (gpr s) 7 (gpr s 14) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x2195
    (mov_r64_r64_effect_step 0x100002192 0x4c 0xf7 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100002192 0x4c 0xf7 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 7) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

private theorem at2195 (h : ToolsTrace.Cursor body209a origin s 0x2195) :
    ∃ t, ToolsTrace.Cursor body209a origin t 0x219a ∧
      gpr t = setReg (gpr s) 6 (10) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x219a
    (mov_r32_imm32_effect_step 0x100002195 0xbe (by decide) 0xa)
    (mov_r32_imm32_effect_exact 0x100002195 0xbe (by decide) 0xa)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 6) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem lineArgs (h : Binary.Site body209a s 0x2192) :
    ∃ t, ToolsTrace.Cursor body209a s t 0x219a ∧
      gpr t 7 = gpr s 14 ∧
      gpr t 6 = 10 ∧
      gpr t 4 = gpr s 4 ∧
      gpr t 5 = gpr s 5 := by
  obtain ⟨a0,p0,e0⟩ := at2192 h.tracked
  obtain ⟨a1,p1,e1⟩ := at2195 p0
  refine ⟨a1,p1,?_⟩
  simp only [e1,e0,setReg]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem call219a [DataModel σ] [StackModel σ] (h : Binary.Site body209a s 0x219a)
    (room : DataWritable s (pushAddr s) 8) : ∃ t, ToolsTrace.Pushed s t 0x1210 (pcAt 0x219f) :=
  ToolsTrace.direct h room 0x1210 0x219f 0xfffff071 rfl rfl rfl rfl (by decide)

end Harness.Proofs.ProcessWorkRun.Diagnostic
