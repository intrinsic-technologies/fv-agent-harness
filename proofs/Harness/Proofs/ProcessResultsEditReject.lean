import Harness.Proofs.ProcessResultsEditLocalSpec
import Harness.Proofs.ProcessResultsEditTail

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

namespace JobChannel.HTTPS.Agent.ProcessResults.Edit
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared Harness.Spec.Headline
open _root_.JobChannel.Harness

open ToolsEffects (body1e7f body1e7fFound body2000 body2000Found)
open ToolsElf (dispatchCode dispatchFound)

variable {s t u origin : CPU} {pc : Nat} {a : Tools.Action} {f : Frame}

theorem AtReply.room (h : AtReply s t pc) (entry : Entry s f a) :
    ToolsShared.Room t := by
  have low := entry.low
  have space := entry.space
  unfold StackRoom at space
  rw [ToolsShared.Room,h.sp]
  omega

private theorem at1eaf (h : ToolsTrace.Cursor body1e7f origin s 0x1eaf) :
    ∃ t, ToolsTrace.Cursor body1e7f origin t 0x1eb6 ∧ gpr t = setReg (gpr s) 7 0x10000c000 := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1eb6
    (lea_r64_effect_step 0x100001eaf 0x48 (by decide) 7 (.rip 0xa14a) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100001eaf 0x48 (by decide) 7 (.rip 0xa14a) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

private theorem at1eb6 (h : ToolsTrace.Cursor body1e7f origin s 0x1eb6) :
    ∃ t, ToolsTrace.Cursor body1e7f origin t 0x1ebd ∧ gpr t = setReg (gpr s) 6 0x100003202 := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1ebd
    (lea_r64_effect_step 0x100001eb6 0x48 (by decide) 6 (.rip 0x1345) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100001eb6 0x48 (by decide) 6 (.rip 0x1345) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

private theorem at1ebd (h : ToolsTrace.Cursor body1e7f origin s 0x1ebd) :
    ∃ t, ToolsTrace.Cursor body1e7f origin t 0x19a9 ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x19a9
    (jmp_rel32_effect_step_data 0x100001ebd 0xfffffae7 (Nat.lt_of_lt_of_le (by decide) h.wide))
    (jmp_rel32_effect_exact_data 0x100001ebd 0xfffffae7 (Nat.lt_of_lt_of_le (by decide) h.wide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem at2009 (h : ToolsTrace.Cursor body2000 origin s 0x2009) :
    ∃ t, ToolsTrace.Cursor body2000 origin t 0x2010 ∧ gpr t = setReg (gpr s) 7 0x10000c000 := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x2010
    (lea_r64_effect_step 0x100002009 0x48 (by decide) 7 (.rip 0x9ff0) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100002009 0x48 (by decide) 7 (.rip 0x9ff0) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

private theorem at2010 (h : ToolsTrace.Cursor body2000 origin s 0x2010) :
    ∃ t, ToolsTrace.Cursor body2000 origin t 0x2017 ∧ gpr t = setReg (gpr s) 6 0x100003169 := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x2017
    (lea_r64_effect_step 0x100002010 0x48 (by decide) 6 (.rip 0x1152) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100002010 0x48 (by decide) 6 (.rip 0x1152) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

private theorem at2017 (h : ToolsTrace.Cursor body2000 origin s 0x2017) :
    ∃ t, ToolsTrace.Cursor body2000 origin t 0x19a9 ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x19a9
    (jmp_rel32_effect_step_data 0x100002017 0xfffff98d (Nat.lt_of_lt_of_le (by decide) h.wide))
    (jmp_rel32_effect_exact_data 0x100002017 0xfffff98d (Nat.lt_of_lt_of_le (by decide) h.wide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

inductive RejectedMode (s t : CPU) : Bool × Bytes → Prop where
  | ready {u src bs} : Away t u → SavedSlots s u → Binary.Site dispatchCode u 0x19a9 →
      PartialReply u [] → ToolsShared.Room u → gpr u 7 = 0x10000c000 → gpr u 6 = src →
      Message src bs → 0 < bs.length → bs.length ≤ 16384 → RejectedMode s t (false,bs)

private theorem deny {c : Region} {src : Word} {bs : Bytes}
    (entry : Entry s f a) (h : AtReply s t pc) (p : ToolsTrace.Cursor c t u 0x19a9)
    (clear : Clear c) (sp : stackPtr u = stackPtr t) (dst : gpr u 7 = 0x10000c000)
    (read : gpr u 6 = src) (msg : Message src bs)
    (pos : 0 < bs.length) (fits : bs.length ≤ 16384) :
    RejectedMode s t (false, bs) := by
  have room : ToolsShared.Room u := by rw [ToolsShared.Room,sp]; exact h.room entry
  have buf := h.buf.same p.mem
  exact .ready (away p.route clear) (chain h.toSavedSlots (stable p.mem sp))
    ⟨p.ready,p.rip,wide,buf.image.code dispatchFound⟩ buf room dst read msg pos fits

theorem deniedOutput {bs : Bytes} (room : ToolsShared.Room t) (pos : 0 < bs.length)
    (out : Denied t u bs) : Output t u (false,bs) :=
  ⟨saved room out.sp out.frame,out.site,.fit out.buf pos,by rw [dword,out.flag]; rfl⟩

theorem rejectedMode (entry : Entry s f a)
    (h : AtReply s t (if ResultIO.modeLengthError a.value then 0x1eaf else 0x2009)) :
    RejectedMode s t (ResultIO.formatted a .badMode) := by
  cases bad : ResultIO.modeLengthError a.value with
  | true =>
    simp only [bad,ite_true] at h
    have p : Binary.Site body1e7f t 0x1eaf :=
      ⟨h.ready,h.ip,wide,h.buf.image.code body1e7fFound⟩
    obtain ⟨u,pu,eu⟩ := at1eaf p.tracked
    obtain ⟨v,pv,ev⟩ := at1eb6 pu
    obtain ⟨w,pw,ew⟩ := at1ebd pv
    simp only [ResultIO.formatted,bad,ite_true]
    exact deny entry h pw (by decide) (by change gpr w 4 = _; rw [ew,ev,eu]; rfl)
      (by rw [ew,ev,eu]; rfl) (by rw [ew,ev]; rfl) .badLength (by decide) (by decide)
  | false =>
    simp only [bad,Bool.false_eq_true,ite_false] at h
    have p : Binary.Site body2000 t 0x2009 :=
      ⟨h.ready,h.ip,wide,h.buf.image.code body2000Found⟩
    obtain ⟨u,pu,eu⟩ := at2009 p.tracked
    obtain ⟨v,pv,ev⟩ := at2010 pu
    obtain ⟨w,pw,ew⟩ := at2017 pv
    simp only [ResultIO.formatted,bad,Bool.false_eq_true,ite_false]
    exact deny entry h pw (by decide) (by change gpr w 4 = _; rw [ew,ev,eu]; rfl)
      (by rw [ew,ev,eu]; rfl) (by rw [ew,ev]; rfl) .badDigit (by decide) (by decide)

theorem RejectedMode.finish {s t : CPU} {value : Bool × Bytes} (h : RejectedMode s t value) :
    ∃ u, Route t u ∧ Output s u value := by
  cases h with
  | ready path slots p buf room dst read msg pos fits =>
    obtain ⟨v,out⟩ := rejection p buf room dst read msg fits
    exact ⟨v,(forget path).join out.route,prepend slots (deniedOutput room pos out)⟩

theorem chmodRejected : ChmodRejected := by
  intro s t f a entry _ _ h
  exact (rejectedMode entry h).finish

end JobChannel.HTTPS.Agent.ProcessResults.Edit
