import Harness.Proofs.WorkRead.Spec

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000

namespace JobChannel.HTTPS.Agent.WorkRead
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared
open ToolsEffects (body1d87 body1d87Found body1e7f body1e7fFound)
open ToolsElf (readEntryCode)

variable {s t origin : CPU}

private theorem pc1dca (h : ToolsTrace.Cursor body1d87 origin s 0x1dca) :
    ∃ t, ToolsTrace.Cursor body1d87 origin t 0x1dd1 ∧
      gpr t = setReg (gpr s) 7 0x10000c000 := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1dd1
    (lea_r64_effect_step 0x100001dca 0x48 (by decide) 7 (.rip 0xa22f) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100001dca 0x48 (by decide) 7 (.rip 0xa22f) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 7) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

private theorem pc1dd1 (h : ToolsTrace.Cursor body1d87 origin s 0x1dd1) :
    ∃ t, ToolsTrace.Cursor body1d87 origin t 0x1dd4 ∧
      gpr t = setReg (gpr s) 3 (gpr s 8) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1dd4
    (mov_r64_r64_effect_step 0x100001dd1 0x4c 0xc3 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100001dd1 0x4c 0xc3 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 3) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 3,.rip]; simp; exact ne) rfl

private theorem pc1dd9 (h : ToolsTrace.Cursor body1d87 origin s 0x1dd9) :
    ∃ t, ToolsTrace.Cursor body1d87 origin t 0x1de0 ∧
      gpr t = setReg (gpr s) 7 0x1000030cc := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1de0
    (lea_r64_effect_step 0x100001dd9 0x48 (by decide) 7 (.rip 0x12ec) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100001dd9 0x48 (by decide) 7 (.rip 0x12ec) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 7) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

private theorem pc1de0 (h : ToolsTrace.Cursor body1d87 origin s 0x1de0) :
    ∃ t, ToolsTrace.Cursor body1d87 origin t 0x1de3 ∧
      gpr t = setReg (gpr s) 6 (gpr s 13) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1de3
    (mov_r64_r64_effect_step 0x100001de0 0x4c 0xee (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100001de0 0x4c 0xee (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 6) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

private theorem pc1ec2 (h : ToolsTrace.Cursor body1e7f origin s 0x1ec2) :
    ∃ t, ToolsTrace.Cursor body1e7f origin t 0x1ec9 ∧
      gpr t = setReg (gpr s) 7 0x10000306d := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1ec9
    (lea_r64_effect_step 0x100001ec2 0x48 (by decide) 7 (.rip 0x11a4) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100001ec2 0x48 (by decide) 7 (.rip 0x11a4) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 7) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

private theorem pc1ec9 (h : ToolsTrace.Cursor body1e7f origin s 0x1ec9) :
    ∃ t, ToolsTrace.Cursor body1e7f origin t 0x1ecc ∧
      gpr t = setReg (gpr s) 6 (gpr s 14) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1ecc
    (mov_r64_r64_effect_step 0x100001ec9 0x4c 0xf6 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100001ec9 0x4c 0xf6 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 6) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem resetArgs : ResetArgs := by
  intro s h
  obtain ⟨a,pa,ea⟩ := pc1dca h.tracked
  obtain ⟨t,pt,et⟩ := pc1dd1 pa
  refine ⟨t,pt,?_⟩
  change _ ∧ _ ∧ gpr t 4 = gpr s 4 ∧ _
  rw [et,ea]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem failedRead : FailedRead := by
  intro s h
  obtain ⟨a,pa,ea⟩ := pc1dd9 h.tracked
  obtain ⟨t,pt,et⟩ := pc1de0 pa
  refine ⟨t,pt,?_⟩
  change _ ∧ _ ∧ gpr t 4 = gpr s 4 ∧ _
  rw [et,ea]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem openError (h : Binary.Site body1e7f s 0x1ec2) :
    ∃ t, ToolsTrace.Cursor body1e7f s t 0x1ecc ∧
      gpr t 7 = 0x10000306d ∧ gpr t 6 = gpr s 14 ∧ gpr t 15 = gpr s 15 ∧
      stackPtr t = stackPtr s ∧ gpr t 5 = gpr s 5 := by
  obtain ⟨a,pa,ea⟩ := pc1ec2 h.tracked
  obtain ⟨t,pt,et⟩ := pc1ec9 pa
  refine ⟨t,pt,?_⟩
  change _ ∧ _ ∧ _ ∧ gpr t 4 = gpr s 4 ∧ _
  rw [et,ea]
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

end JobChannel.HTTPS.Agent.WorkRead
