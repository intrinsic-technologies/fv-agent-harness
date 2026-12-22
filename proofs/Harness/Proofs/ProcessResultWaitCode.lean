import Harness.Proofs.ProcessResultWaitSpec

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

namespace JobChannel.HTTPS.Agent.ProcessResults.Run.WaitReplay
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared
open ToolsEffects (body1c35 body1c35Found)

variable {s t origin : CPU}

private theorem store1d10 (h : Binary.Site body1c35 s 0x1d10)
    (w : DataWritable s (gpr s 5 + (-0x80#64)) 4) :
    ∃ t, ToolsTrace.PutBlock s t 0x1d17 (gpr s 5 + (-0x80#64)) (0#32) := by
  refine ToolsTrace.putBlock (n := 32) h 0x1d17 w (0#32)
    (mov_m32_imm32_effect_step_data 0x100001d10 (.base 5 (.d8 0x80)) (by decide) (by decide) (by decide) 0x0)
    (mov_m32_imm32_effect_exact_data 0x100001d10 (.base 5 (.d8 0x80)) (by decide) (by decide) (by decide) 0x0)
    ⟨h.rip,w⟩ rfl rfl (by rw [movM32Imm32Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM32Imm32Effect]) rfl)

private theorem at1d17 (h : ToolsTrace.Cursor body1c35 origin s 0x1d17) :
    ∃ t, ToolsTrace.Cursor body1c35 origin t 0x1d1b ∧
      gpr t = setReg (gpr s) 6 ((gpr s 5 + (-0x80#64))) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1d1b
    (lea_r64_effect_step 0x100001d17 0x48 (by decide) 6 (.base 5 (.d8 0x80)) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100001d17 0x48 (by decide) 6 (.base 5 (.d8 0x80)) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

private theorem at1d1b (h : ToolsTrace.Cursor body1c35 origin s 0x1d1b) :
    ∃ t, ToolsTrace.Cursor body1c35 origin t 0x1d20 ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1d20
    (nop_m_effect_step 0x100001d1b [] (by decide) (by decide) (.sib 0 (some 0) 0 (.d8 0)) (by decide) (by decide) (by decide))
    (nop_m_effect_exact 0x100001d1b [] (by decide) (by decide) (.sib 0 (some 0) 0 (.d8 0)) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

theorem initStatus (h : Binary.Site body1c35 s 0x1d10) (image : Loaded s.external)
    (area : Area (gpr s 5 + (-128#64)) 4)
    (low : 0x10000c000 ≤ (gpr s 5 + (-128#64)).toNat) :
    ∃ t, ToolsTrace.LocalPath body1c35 s t ∧ Binary.Site body1c35 t 0x1d20 ∧
      Changed s.external t.external (SpanAt (gpr s 5 + (-128#64)) 4) ∧
      gpr t = setReg (gpr s) 6 (gpr s 5 + (-128#64)) ∧
      memLoad t.external (gpr s 5 + (-128#64)) 32 = 0 := by
  obtain ⟨u,store⟩ := store1d10 h (image.write area)
  have delta : Changed s.external u.external (SpanAt (gpr s 5 + (-128#64)) 4) := by
    rw [store.mem]
    exact change _ _ (0#32) ⟨low,by unfold Area at area; omega⟩
  have next : Binary.Site body1c35 u 0x1d17 :=
    ⟨store.ready,store.rip,wide,(delta.live image).code body1c35Found⟩
  obtain ⟨v,pv,ev⟩ := at1d17 next.tracked
  obtain ⟨t,pt,et⟩ := at1d1b pv
  refine ⟨t,(store.path h.tracked).join pt.route,pt.toSite,?_,?_,?_⟩
  · rw [pt.mem]; exact delta
  · rw [et,ev,store.regs]
  · rw [pt.mem,store.mem]
    exact image.self _ (0#32) area (by decide) (by decide)

private theorem at1d20 (h : ToolsTrace.Cursor body1c35 origin s 0x1d20) :
    ∃ t, ToolsTrace.Cursor body1c35 origin t 0x1d25 ∧
      gpr t = setReg (gpr s) 0 (0x18) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1d25
    (mov_r32_imm32_effect_step 0x100001d20 0xb8 (by decide) 0x18)
    (mov_r32_imm32_effect_exact 0x100001d20 0xb8 (by decide) 0x18)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

private theorem at1d25 (h : ToolsTrace.Cursor body1c35 origin s 0x1d25) :
    ∃ t, ToolsTrace.Cursor body1c35 origin t 0x1d28 ∧
      gpr t = setReg (gpr s) 7 (gpr s 14) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1d28
    (mov_r64_r64_effect_step 0x100001d25 0x4c 0xf7 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100001d25 0x4c 0xf7 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

private theorem at1d28 (h : ToolsTrace.Cursor body1c35 origin s 0x1d28) :
    ∃ t, ToolsTrace.Cursor body1c35 origin t 0x1d2a ∧
      gpr t = setReg (gpr s) 2 ((dword s 2 ^^^ dword s 2).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1d2a
    (xor_r32_r32_effect_step 0x100001d28 0xd2 (by decide))
    (xor_r32_r32_effect_exact 0x100001d28 0xd2 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.flags,.rip]; simp; exact ne) rfl

private theorem at1d2a (h : ToolsTrace.Cursor body1c35 origin s 0x1d2a) :
    ∃ t, ToolsTrace.Cursor body1c35 origin t 0x1d2d ∧
      gpr t = setReg (gpr s) 10 ((dword s 10 ^^^ dword s 10).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1d2d
    (xor_r32_r32_rex_effect_step 0x100001d2a 0x45 0xd2 (by decide) (by decide))
    (xor_r32_r32_rex_effect_exact 0x100001d2a 0x45 0xd2 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 10) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 10,.flags,.rip]; simp; exact ne) rfl

theorem arguments (h : Binary.Site body1c35 s 0x1d20) :
    ∃ t, ToolsTrace.Cursor body1c35 s t 0x1d2d ∧
      gpr t 0 = 24 ∧ gpr t 7 = gpr s 14 ∧ gpr t 2 = 0 ∧ gpr t 10 = 0 ∧
      Keep s t [0,7,2,10] := by
  obtain ⟨a,pa,ea⟩ := at1d20 h.tracked
  obtain ⟨b,pb,eb⟩ := at1d25 pa
  obtain ⟨c,pc,ec⟩ := at1d28 pb
  obtain ⟨t,pt,et⟩ := at1d2a pc
  rw [BitVec.xor_self] at ec et
  refine ⟨t,pt,?_,?_,?_,?_,?_⟩
  · rw [et,ec,eb,ea] <;> rfl
  · rw [et,ec,eb,ea] <;> rfl
  · rw [et,ec] <;> rfl
  · rw [et] <;> rfl
  · intro d hd
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hd
    rw [et,ec,eb,ea]
    simp only [setReg,ite_eq_right hd.1,ite_eq_right hd.2.1,
      ite_eq_right hd.2.2.1,ite_eq_right hd.2.2.2]

end JobChannel.HTTPS.Agent.ProcessResults.Run.WaitReplay
