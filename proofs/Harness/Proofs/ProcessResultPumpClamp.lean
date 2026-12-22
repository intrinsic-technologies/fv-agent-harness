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

private theorem at1cd4 (h : ToolsTrace.Cursor body1c35 origin s 0x1cd4) :
    ∃ t, ToolsTrace.Cursor body1c35 origin t 0x1cda ∧
      gpr t = setReg (gpr s) 13 (0x3f80) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1cda
    (mov_r32_imm32_rex_effect_step 0x100001cd4 0x41 0xbd (by decide) (by decide) 0x3f80)
    (mov_r32_imm32_rex_effect_exact 0x100001cd4 0x41 0xbd (by decide) (by decide) 0x3f80)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 13) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 13,.rip]; simp; exact ne) rfl

private theorem at1cda (h : ToolsTrace.Cursor body1c35 origin s 0x1cda) :
    ∃ t, ToolsTrace.Cursor body1c35 origin t 0x1cdd ∧
      gpr t = setReg (gpr s) 13 (gpr s 13 - gpr s 3) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1cdd
    (sub_r64_r64_effect_step 0x100001cda 0x49 0xdd (by decide) (by decide))
    (sub_r64_r64_effect_exact 0x100001cda 0x49 0xdd (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 13) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 13,.flags,.rip]; simp; exact ne) rfl

private theorem at1cdd (h : ToolsTrace.Cursor body1c35 origin s 0x1cdd) :
    ∃ t, ToolsTrace.Cursor body1c35 origin t 0x1ce0 ∧
      gpr t = gpr s ∧
      cond t 2 = decide ((gpr s 0).toNat < (gpr s 13).toNat) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1ce0
    (cmp_r64_r64_effect_step 0x100001cdd 0x4c 0xe8 (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x100001cdd 0x4c 0xe8 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (gpr s 0) (gpr s 13) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_2,f,Refine.cmpSpec_CF]

private theorem at1ce0 (h : ToolsTrace.Cursor body1c35 origin s 0x1ce0) :
    ∃ t, ToolsTrace.Cursor body1c35 origin t 0x1ce4 ∧
      gpr t = setReg (gpr s) 13 (if cond s 2 then gpr s 0 else gpr s 13) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1ce4
    (X86Proofs.Lift.StepEffect.atFlags fun c => (cmov_r64_r64_effect_step 0x100001ce0 2 0x4c (by decide) 0xe8 (by decide) c))
    (X86Proofs.Lift.StepExact.atFlags fun c => (cmov_r64_r64_effect_exact 0x100001ce0 2 0x4c (by decide) 0xe8 (by decide) c))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 13) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 13,.rip]; simp; exact ne) rfl

private theorem at1ce4 (h : ToolsTrace.Cursor body1c35 origin s 0x1ce4) :
    ∃ t, ToolsTrace.Cursor body1c35 origin t 0x1ceb ∧
      gpr t = setReg (gpr s) 0 (0x100042350) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1ceb
    (lea_r64_effect_step 0x100001ce4 0x48 (by decide) 0 (.rip 0x40665) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100001ce4 0x48 (by decide) 0 (.rip 0x40665) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

private theorem at1ceb (h : ToolsTrace.Cursor body1c35 origin s 0x1ceb) :
    ∃ t, ToolsTrace.Cursor body1c35 origin t 0x1cef ∧
      gpr t = setReg (gpr s) 7 ((gpr s 0 + (gpr s 3 <<< 0) + 0x0)) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1cef
    (lea_r64_effect_step 0x100001ceb 0x48 (by decide) 7 (.sib 0 (some 3) 0 .none) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100001ceb 0x48 (by decide) 7 (.sib 0 (some 3) 0 .none) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

private theorem at1cef (h : ToolsTrace.Cursor body1c35 origin s 0x1cef) :
    ∃ t, ToolsTrace.Cursor body1c35 origin t 0x1cf2 ∧
      gpr t = setReg (gpr s) 6 (gpr s 15) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1cf2
    (mov_r64_r64_effect_step 0x100001cef 0x4c 0xfe (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100001cef 0x4c 0xfe (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

private theorem at1cf2 (h : ToolsTrace.Cursor body1c35 origin s 0x1cf2) :
    ∃ t, ToolsTrace.Cursor body1c35 origin t 0x1cf5 ∧
      gpr t = setReg (gpr s) 2 (gpr s 13) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1cf5
    (mov_r64_r64_effect_step 0x100001cf2 0x4c 0xea (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100001cf2 0x4c 0xea (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem copyOutput (h : Binary.Site body1c35 s 0x1ce4) :
    ∃ t, ToolsTrace.Cursor body1c35 s t 0x1cf5 ∧
      gpr t 4 = gpr s 4 ∧
      gpr t 5 = gpr s 5 ∧
      gpr t 14 = gpr s 14 ∧
      gpr t 12 = gpr s 12 ∧
      gpr t 15 = gpr s 15 ∧
      gpr t 7 = 0x100042350 + (gpr s 3 <<< 0) + 0 ∧
      gpr t 6 = gpr s 15 ∧
      gpr t 2 = gpr s 13 ∧
      gpr t 3 = gpr s 3 ∧
      gpr t 13 = gpr s 13 := by
  obtain ⟨a0,p0,e0⟩ := at1ce4 h.tracked
  obtain ⟨a1,p1,e1⟩ := at1ceb p0
  obtain ⟨a2,p2,e2⟩ := at1cef p1
  obtain ⟨a3,p3,e3⟩ := at1cf2 p2
  refine ⟨a3,p3,?_⟩
  simp only [e3,e2,e1,e0,setReg]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem call1cf5 (h : Binary.Site body1c35 s 0x1cf5)
    (room : DataWritable s (pushAddr s) 8) : ∃ t, ToolsTrace.Pushed s t 0xef0 (pcAt 0x1cfa) :=
  ToolsTrace.direct h room 0xef0 0x1cfa 0xfffff1f6 rfl rfl rfl rfl (by decide)

private theorem at1cfa (h : ToolsTrace.Cursor body1c35 origin s 0x1cfa) :
    ∃ t, ToolsTrace.Cursor body1c35 origin t 0x1cfd ∧
      gpr t = setReg (gpr s) 3 (gpr s 3 + gpr s 13) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1cfd
    (add_r64_r64_effect_step 0x100001cfa 0x4c 0xeb (by decide) (by decide))
    (add_r64_r64_effect_exact 0x100001cfa 0x4c 0xeb (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 3) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 3,.flags,.rip]; simp; exact ne) rfl

private theorem at1cfd (h : ToolsTrace.Cursor body1c35 origin s 0x1cfd) :
    ∃ t, ToolsTrace.Cursor body1c35 origin t 0x1cb3 ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1cb3
    (jmp_rel8_effect_step_data 0x100001cfd 0xb4 (Nat.lt_of_lt_of_le (by decide) h.wide))
    (jmp_rel8_effect_exact_data 0x100001cfd 0xb4 (Nat.lt_of_lt_of_le (by decide) h.wide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem advanceOutput (h : Binary.Site body1c35 s 0x1cfa) :
    ∃ t, ToolsTrace.Cursor body1c35 s t 0x1cb3 ∧
      gpr t 4 = gpr s 4 ∧
      gpr t 5 = gpr s 5 ∧
      gpr t 14 = gpr s 14 ∧
      gpr t 12 = gpr s 12 ∧
      gpr t 15 = gpr s 15 ∧
      gpr t 3 = gpr s 3 + gpr s 13 := by
  obtain ⟨a0,p0,e0⟩ := at1cfa h.tracked
  obtain ⟨a1,p1,e1⟩ := at1cfd p0
  refine ⟨a1,p1,?_⟩
  simp only [e1,e0,setReg]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem clampOutput (h : Binary.Site body1c35 s 0x1cd4)
    (ok : (gpr s 3).toNat ≤ Harness.resultMax - 128) :
    ∃ t, ToolsTrace.Cursor body1c35 s t 0x1ce4 ∧
      gpr t 4 = gpr s 4 ∧ gpr t 5 = gpr s 5 ∧ gpr t 14 = gpr s 14 ∧
      gpr t 12 = gpr s 12 ∧ gpr t 3 = gpr s 3 ∧ gpr t 15 = gpr s 15 ∧
      (gpr t 13).toNat = min (gpr s 0).toNat (16256 - (gpr s 3).toNat) ∧
      (gpr t 3).toNat + (gpr t 13).toNat ≤ Harness.resultMax - 128 := by
  obtain ⟨a,pa,ea⟩ := at1cd4 h.tracked
  obtain ⟨b,pb,eb⟩ := at1cda pa
  obtain ⟨c,pc,ec,f⟩ := at1cdd pb
  obtain ⟨t,pt,et⟩ := at1ce0 pc
  have rb : gpr b 13 = 16256 - gpr s 3 := by rw [eb,ea]; rfl
  have ra : gpr b 0 = gpr s 0 := by rw [eb,ea]; rfl
  have len : gpr t 3 = gpr s 3 := by rw [et,ec,eb,ea]; rfl
  have le : gpr s 3 ≤ 16256 := ok
  have avail : (gpr b 13).toNat = 16256 - (gpr s 3).toNat := by
    rw [rb,BitVec.toNat_sub_of_le le]
    rfl
  have take : (gpr t 13).toNat = min (gpr s 0).toNat (16256 - (gpr s 3).toNat) := by
    rw [et,f,ec]
    change (if decide ((gpr b 0).toNat < (gpr b 13).toNat) then gpr b 0 else gpr b 13).toNat = _
    simp only [ra,avail,decide_eq_true_eq]
    split <;> omega
  refine ⟨t,pt,by rw [et,ec,eb,ea]; rfl,by rw [et,ec,eb,ea]; rfl,by rw [et,ec,eb,ea]; rfl,by rw [et,ec,eb,ea]; rfl,len,by rw [et,ec,eb,ea]; rfl,take,?_⟩
  rw [len,take]
  unfold Harness.resultMax at *
  omega

end JobChannel.HTTPS.Agent.ProcessResults.Run.DrainLoop
