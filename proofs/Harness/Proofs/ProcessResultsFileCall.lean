import Harness.Proofs.ProcessResultsFileLimit

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000

namespace JobChannel.HTTPS.Agent.ProcessResults
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared
open ToolsEffects (body1d87 body1d87Found)

variable {s t u : CPU} {off count : Nat}

theorem CopyFromRead.enter (h : CopyFromRead s t off count)
    (room : DataWritable t (pushAddr t) 8) :
    ∃ a, ToolsTrace.Pushed t a 0x1130 (pcAt (if off + count ≤ 16320 then 0x1e71 else 0x1e4b)) := by
  have site := h.path.toSite
  by_cases full : off + count ≤ 16320
  · rw [ite_eq_left full] at site ⊢
    exact ToolsTrace.direct site room 0x1130 0x1e71 0xfffff2bf rfl rfl rfl rfl (by decide)
  · rw [ite_eq_right full] at site ⊢
    exact ToolsTrace.direct site room 0x1130 0x1e4b 0xfffff2e5 rfl rfl rfl rfl (by decide)

theorem markerArg (site : Binary.Site body1d87 s 0x1e4b) (ptr : gpr s 13 = 0x10000c000) :
    ∃ t, ToolsTrace.Cursor body1d87 s t 0x1e55 ∧
      gpr t = setReg (setReg (gpr s) 7 0x10000c000) 6 0x1000032a2 := by
  obtain ⟨a,pa,ea⟩ := ToolsTrace.exec site.tracked 0x1e4e
    (mov_r64_r64_effect_step 0x100001e4b 0x4c 0xef (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100001e4b 0x4c 0xef (by decide) (by decide))
    site.rip rfl rfl rfl rfl
  have ra : gpr a = setReg (gpr s) 7 (gpr s 13) := written (t := a) (s := s) (d := 7)
    ea.writes (fun j ne => ea.agrees.agree (.reg j)
      (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl)
  obtain ⟨t,pt,et⟩ := ToolsTrace.exec pa 0x1e55
    (lea_r64_effect_step 0x100001e4e 0x48 (by decide) 6 (.rip 0x144d) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100001e4e 0x48 (by decide) 6 (.rip 0x144d) (by decide) (by decide) (by decide))
    pa.rip rfl rfl rfl rfl
  have rt : gpr t = setReg (gpr a) 6 0x1000032a2 := written (t := t) (s := a) (d := 6)
    et.writes (fun j ne => et.agrees.agree (.reg j)
      (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl)
  exact ⟨t,pt,by rw [rt,ra,ptr]⟩

theorem markerCall (site : Binary.Site body1d87 s 0x1e55)
    (room : DataWritable s (pushAddr s) 8) :
    ∃ t, ToolsTrace.Pushed s t 0x1190 (pcAt 0x1e5a) :=
  ToolsTrace.direct site room 0x1190 0x1e5a 0xfffff336 rfl rfl rfl rfl (by decide)

end JobChannel.HTTPS.Agent.ProcessResults
