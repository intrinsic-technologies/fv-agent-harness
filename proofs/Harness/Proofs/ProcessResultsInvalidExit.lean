import Harness.Proofs.ProcessResultsInvalidSpec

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
open _root_.JobChannel.Harness (text)
open ToolsElf (utfCode utfFound)

namespace Invalid

private theorem pc370 (h : ToolsTrace.Cursor utfCode origin s 0x370) :
    ∃ t, ToolsTrace.Cursor utfCode origin t 0x373 ∧
      gpr t = setReg (gpr s) 7 ((dword s 8).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x373
    (mov_r32_r32_rex_effect_step 0x100000370 0x44 0xc7 (by decide) (by decide))
    (mov_r32_r32_rex_effect_exact 0x100000370 0x44 0xc7 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 7) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl)⟩

private theorem pc373 (h : ToolsTrace.Cursor utfCode origin s 0x373) :
    ∃ t, ToolsTrace.Cursor utfCode origin t 0x376 ∧
      gpr t = gpr s ∧ cond t 4 = (octet s 6 == 0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x376
    (test_r8_r8_rex_effect_step 0x100000373 0x40 0xf6 (by decide) (by decide))
    (test_r8_r8_rex_effect_exact 0x100000373 0x40 0xf6 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl,?_⟩
  have z : (CoreTransfer.status t).ZF = ((octet s 6 &&& octet s 6) == 0) := e.flags.2.2.2.1
  rw [CoreTransfer.cond,condHolds_4,z,BitVec.and_self]

private theorem pc376 (h : ToolsTrace.Cursor utfCode origin s 0x376) :
    ∃ t, ToolsTrace.Cursor utfCode origin t (if cond s 4 then 0x310 else 0x378) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 4 then 0x310 else 0x378)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000376) (jcc_rel8_effect_step 0x100000376 4 0x98) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000376) (jcc_rel8_effect_exact 0x100000376 4 0x98) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x310 else pcAt 0x378) = _
                          cases cond s 4 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

private theorem pc378 (h : ToolsTrace.Cursor utfCode origin s 0x378) :
    ∃ t, ToolsTrace.Cursor utfCode origin t 0x410 ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x410
    (jmp_rel32_effect_step_data 0x100000378 0x93 (Nat.lt_of_lt_of_le (by decide) wide))
    (jmp_rel32_effect_exact_data 0x100000378 0x93 (Nat.lt_of_lt_of_le (by decide) wide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

private theorem pc410 (h : ToolsTrace.Cursor utfCode origin s 0x410) :
    ∃ t, ToolsTrace.Cursor utfCode origin t 0x412 ∧
      gpr t = gpr s ∧ cond t 5 = !(dword s 2 == 0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x412
    (test_r32_r32_effect_step 0x100000410 0xd2 (by decide))
    (test_r32_r32_effect_exact 0x100000410 0xd2 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl,?_⟩
  have z : (CoreTransfer.status t).ZF = ((dword s 2 &&& dword s 2) == 0) := e.flags.2.2.2.1
  rw [CoreTransfer.cond,condHolds_5,z,BitVec.and_self]

private theorem pc412 (h : ToolsTrace.Cursor utfCode origin s 0x412) :
    ∃ t, ToolsTrace.Cursor utfCode origin t (if cond s 5 then 0x1cb else 0x418) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 5 then 0x1cb else 0x418)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000412) (jcc_rel32_effect_step 0x100000412 5 0xfffffdb3) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000412) (jcc_rel32_effect_exact 0x100000412 5 0xfffffdb3) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0x1cb else pcAt 0x418) = _
                          cases cond s 5 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

structure Guard (origin s : CPU) : Prop where
  count : dword s 2 ≠ 0
  saved : gpr s 5 = gpr origin 5
  cap : gpr s 13 = gpr origin 13 ∧ gpr s 4 = gpr origin 4 ∧ gpr s 14 = gpr origin 14 ∧
    gpr s 12 = gpr origin 12

theorem Guard.move (h : Guard origin s) (same : gpr t = gpr s) : Guard origin t :=
  ⟨by rw [dword,same]; exact h.count, by rw [same,h.saved], by rw [same]; exact h.cap⟩

theorem reject (h : ToolsTrace.Cursor utfCode origin s 0x373)
    (guard : Guard origin s) (flag : octet s 6 = 1) : Rejected origin := by
  obtain ⟨a,pa,ea,z⟩ := pc373 h
  obtain ⟨b,pb,eb⟩ := pc376 pa
  rw [z,flag,ite_eq_right (by decide : ¬ ((1 : BitVec 8) == 0) = true)] at pb
  obtain ⟨c,pc,ec⟩ := pc378 pb
  obtain ⟨d,pd,ed,test⟩ := pc410 pc
  obtain ⟨t,pt,et⟩ := pc412 pd
  have before := guard.move (ec.trans (eb.trans ea))
  rw [test,beq_eq_false_iff_ne.mpr before.count,Bool.not_false,ite_eq_left rfl] at pt
  have after := before.move (et.trans ed)
  exact ⟨t,pt,after.saved,after.cap⟩

theorem rejectEarly (h : ToolsTrace.Cursor utfCode origin s 0x370)
    (guard : Guard origin s) (flag : octet s 6 = 1) : Rejected origin := by
  obtain ⟨a,pa,ea⟩ := pc370 h
  apply reject pa
  · exact ⟨by rw [dword,ea]; exact guard.count,by rw [ea]; exact guard.saved,
      by rw [ea]; exact guard.cap⟩
  · rw [octet,ea]; exact flag

end Invalid
end JobChannel.HTTPS.Agent.ProcessResults
