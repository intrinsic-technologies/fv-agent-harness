import Harness.Proofs.WorkStatSpec

set_option autoImplicit false

namespace JobChannel.HTTPS.Agent.WorkStat
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared ToolsElf
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 1200000

variable {s t origin : CPU}

private theorem at1b4c (h : ToolsTrace.Cursor statEntryCode origin s 0x1b4c) :
    ∃ t, ToolsTrace.Cursor statEntryCode origin t 0x1b53 ∧
      gpr t = setReg (gpr s) 6 (0x10002c0d0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1b53
    (lea_r64_effect_step 0x100001b4c 0x48 (by decide) 6 (.rip 0x2a57d) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100001b4c 0x48 (by decide) 6 (.rip 0x2a57d) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

private theorem at1b53 (h : ToolsTrace.Cursor statEntryCode origin s 0x1b53) :
    ∃ t, ToolsTrace.Cursor statEntryCode origin t 0x1b57 ∧
      gpr t = setReg (gpr s) 2 ((gpr s 5 + (-0x80#64))) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1b57
    (lea_r64_effect_step 0x100001b53 0x48 (by decide) 2 (.base 5 (.d8 0x80)) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100001b53 0x48 (by decide) 2 (.base 5 (.d8 0x80)) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

private theorem at1b57 (h : ToolsTrace.Cursor statEntryCode origin s 0x1b57) :
    ∃ t, ToolsTrace.Cursor statEntryCode origin t 0x1b5c ∧
      gpr t = setReg (gpr s) 7 (0x8) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1b5c
    (mov_r32_imm32_effect_step 0x100001b57 0xbf (by decide) 0x8)
    (mov_r32_imm32_effect_exact 0x100001b57 0xbf (by decide) 0x8)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem arguments : Arguments := by
  intro s p
  obtain ⟨a,pa,ea⟩ := at1b4c p.tracked
  obtain ⟨b,pb,eb⟩ := at1b53 pa
  obtain ⟨c,pc,ec⟩ := at1b57 pb
  refine ⟨c,pc,?_⟩
  change _ ∧ _ ∧ _ ∧ gpr c 4 = gpr s 4 ∧ _
  rw [ec,eb,ea]
  exact ⟨rfl,rfl,by rw [BitVec.sub_eq_add_neg] <;> rfl,rfl,rfl⟩

theorem push {s : CPU} (site : Binary.Site statEntryCode s 0x1b5c)
    (room : DataWritable s (pushAddr s) 8) :
    ∃ t, ToolsTrace.Pushed s t 0x2250 (pcAt 0x1b61) :=
  ToolsTrace.direct site room 0x2250 0x1b61 0x6ef rfl rfl rfl rfl (by decide)

end JobChannel.HTTPS.Agent.WorkStat
