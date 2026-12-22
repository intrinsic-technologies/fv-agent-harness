import Harness.Proofs.ProcessResultsRoute
import Harness.Proofs.ProcessResultsResetReturn
import Harness.Proofs.ProcessResultsStringReturn
import Harness.Proofs.ProcessResultsEncode

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

namespace JobChannel.HTTPS.Agent.ProcessResults
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared
variable {s t u origin : CPU}
open ToolsElf (outputCode outputFound headerAddr)
open _root_.JobChannel.Harness (literal Frame)

theorem at1cb (h : ToolsTrace.Cursor outputCode origin s 0x1cb) :
    ∃ t, ToolsTrace.Cursor outputCode origin t 0x1d2 ∧
      gpr t = setReg (gpr s) 15 (0x10000c000) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1d2
    (lea_r64_effect_step 0x1000001cb 0x4c (by decide) 7 (.rip 0xbe2e) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x1000001cb 0x4c (by decide) 7 (.rip 0xbe2e) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 15) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 15,.rip]; simp; exact ne) rfl

theorem at1d2 (h : ToolsTrace.Cursor outputCode origin s 0x1d2) :
    ∃ t, ToolsTrace.Cursor outputCode origin t 0x1d5 ∧
      gpr t = setReg (gpr s) 7 (gpr s 15) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1d5
    (mov_r64_r64_effect_step 0x1000001d2 0x4c 0xff (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x1000001d2 0x4c 0xff (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem call1d5 (h : Binary.Site outputCode s 0x1d5)
    (room : DataWritable s (pushAddr s) 8) : ∃ t, ToolsTrace.Pushed s t 0x1010 (pcAt 0x1da) :=
  ToolsTrace.direct h room 0x1010 0x1da 0xe36 rfl rfl rfl rfl (by decide)

theorem at1da (h : ToolsTrace.Cursor outputCode origin s 0x1da) :
    ∃ t, ToolsTrace.Cursor outputCode origin t 0x1dd ∧
      gpr t = setReg (gpr s) 7 (gpr s 15) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1dd
    (mov_r64_r64_effect_step 0x1000001da 0x4c 0xff (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x1000001da 0x4c 0xff (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem at1dd (h : ToolsTrace.Cursor outputCode origin s 0x1dd) :
    ∃ t, ToolsTrace.Cursor outputCode origin t 0x1e4 ∧
      gpr t = setReg (gpr s) 6 (0x10000311c) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1e4
    (lea_r64_effect_step 0x1000001dd 0x48 (by decide) 6 (.rip 0x2f38) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x1000001dd 0x48 (by decide) 6 (.rip 0x2f38) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem call1e4 (h : Binary.Site outputCode s 0x1e4)
    (room : DataWritable s (pushAddr s) 8) : ∃ t, ToolsTrace.Pushed s t 0x1190 (pcAt 0x1e9) :=
  ToolsTrace.direct h room 0x1190 0x1e9 0xfa7 rfl rfl rfl rfl (by decide)

theorem at1e9 (h : ToolsTrace.Cursor outputCode origin s 0x1e9) :
    ∃ t, ToolsTrace.Cursor outputCode origin t 0x1eb ∧
      gpr t = setReg (gpr s) 0 ((dword s 0 ^^^ dword s 0).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1eb
    (xor_r32_r32_effect_step 0x1000001e9 0xc0 (by decide))
    (xor_r32_r32_effect_exact 0x1000001e9 0xc0 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

def replacement : Frame := ⟨0x81,literal "tools: non-text or oversized output"⟩

end JobChannel.HTTPS.Agent.ProcessResults
