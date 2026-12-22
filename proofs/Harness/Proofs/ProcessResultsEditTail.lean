import Harness.Proofs.ProcessResultsEditGuardSpec
import Harness.Proofs.ProcessResultsSlots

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

open ToolsEffects (body1b4c body1b4cFound body2000 body2000Found)
variable {s t u origin : CPU} {result : Bool × Bytes}

abbrev Clear (c : Region) : Prop :=
  (¬ ((pcAt c.base).toNat ≤ ToolIO.toolArgsReturnPC.toNat ∧
    ToolIO.toolArgsReturnPC.toNat < (pcAt c.base).toNat + c.bytes.length)) ∧
  (¬ ((pcAt c.base).toNat ≤ ToolIO.dispatchPC.toNat ∧
    ToolIO.dispatchPC.toNat < (pcAt c.base).toNat + c.bytes.length))

abbrev Away := ProcessTools.Path ProcessTools.OffGate

theorem away {c : Region} (p : ToolsTrace.LocalPath c s t) (clear : Clear c) : Away s t := by
  induction p with
  | nil => exact .nil _
  | cons member step _ ih =>
    refine .cons ⟨?_,?_⟩ step ih
    · intro hit
      rw [Member,hit] at member
      exact clear.1 member
    · intro hit
      rw [Member,hit] at member
      exact clear.2 member

theorem forget (path : Away s t) : Route s t := by
  induction path with
  | nil => exact .nil _
  | cons _ step _ ih => exact .cons step ih

theorem chain {u : CPU} (h : SavedSlots s t) (g : SavedSlots t u) : SavedSlots s u :=
  h.trans g

theorem prepend (prev : SavedSlots s t) (out : Output t u result) : Output s u result :=
  out.earlier prev

theorem stable (mem : t.external = s.external) (sp : stackPtr t = stackPtr s) :
    SavedSlots s t := .same sp mem

theorem saved (room : ToolsShared.Room s) (sp : stackPtr t = stackPtr s)
    (frame : Changed s.external t.external (putFootprint s)) : SavedSlots s t := by
  have base : replyBufferAddr.toNat = 0x10002c200 := rfl
  have addr : (0x10000c008 : Word).toNat = 0x10000c008 := rfl
  unfold ToolsShared.Room at room
  refine ⟨sp,?_,SameArgv.ofChange frame ?_⟩
  · intro off lo hi
    have loc : (stackPtr s + BitVec.ofNat 64 off).toNat = (stackPtr s).toNat + off :=
      bump_nat _ _ (by omega)
    rw [sp]
    exact frame.load _ _ (by omega) (by unfold putFootprint Spills SpanAt; intros; omega)
  · unfold putFootprint Spills SpanAt
    intros
    omega

private theorem at1c22 (h : ToolsTrace.Cursor body1b4c origin s 0x1c22) :
    ∃ t, ToolsTrace.Cursor body1b4c origin t 0x1c25 ∧
      gpr t = setReg (gpr s) 7 (gpr s 3) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1c25
    (mov_r64_r64_effect_step 0x100001c22 0x48 0xdf (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100001c22 0x48 0xdf (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 7) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

private theorem at1c2a (h : ToolsTrace.Cursor body1b4c origin s 0x1c2a) :
    ∃ t, ToolsTrace.Cursor body1b4c origin t 0x1c30 ∧
      gpr t = setReg (gpr s) 15 1 := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1c30
    (mov_r32_imm32_rex_effect_step 0x100001c2a 0x41 0xbf (by decide) (by decide) 0x1)
    (mov_r32_imm32_rex_effect_exact 0x100001c2a 0x41 0xbf (by decide) (by decide) 0x1)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 15) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 15,.rip]; simp; exact ne) rfl

private theorem at1c30 (h : ToolsTrace.Cursor body1b4c origin s 0x1c30) :
    ∃ t, ToolsTrace.Cursor body1b4c origin t 0x2085 ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x2085
    (jmp_rel32_effect_step_data 0x100001c30 0x450 (Nat.lt_of_lt_of_le (by decide) h.wide))
    (jmp_rel32_effect_exact_data 0x100001c30 0x450 (Nat.lt_of_lt_of_le (by decide) h.wide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

theorem guardedTail : GuardedTail := by
  intro s src xs bs p buf room dst read area separate data clean pos small fits
  obtain ⟨a,pa,ea⟩ := at1c22 p.tracked
  have sp : stackPtr a = stackPtr s := by change gpr a 4 = _; rw [ea]; rfl
  have space : ToolsShared.Room a := by rw [ToolsShared.Room,sp]; exact room
  have input : StringCall a src xs bs :=
    ⟨buf.same pa.mem,space,area,separate,by rw [pa.mem]; exact data,clean,
      by rw [ea]; exact dst,by rw [ea]; exact read,small,fits⟩
  have writable : DataWritable a (pushAddr a) 8 :=
    input.buf.image.write (.inr (by
      have low := space.push
      unfold ToolsShared.Room at space
      omega))
  obtain ⟨b,call⟩ := ToolsTrace.direct pa.toSite writable 0x1190 0x1c2a
    0xfffff566 rfl rfl rfl rfl (by decide)
  obtain ⟨c,out⟩ := input.finish call (by decide)
  have next : Binary.Site body1b4c c 0x1c2a :=
    ⟨out.ready,out.rip,wide,out.buf.image.code body1b4cFound⟩
  obtain ⟨d,pd,ed⟩ := at1c2a next.tracked
  obtain ⟨t,pt,et⟩ := at1c30 pd
  have reply := out.buf.same pt.mem
  have stack : stackPtr t = stackPtr s := by
    change gpr t 4 = _
    rw [et,ed]
    exact (out.keep 4 (by decide)).trans sp
  have frame := out.frame
  unfold putFootprint Spills at frame
  rw [pa.mem,sp] at frame
  have before : ProcessTools.OffGate a := by unfold ProcessTools.OffGate; rw [pa.rip]; decide
  refine ⟨t,(away pa.route (by decide)).join (.cons before call.trace
    ((away out.path (by decide)).join (away pt.route (by decide)))),
    saved room stack (by rw [pt.mem]; exact frame),
    ⟨pt.ready,pt.rip,wide,reply.image.code body2000Found⟩,
    .fit reply (by change 0 < (xs ++ bs).length; rw [List.length_append]; omega),?_⟩
  have ok : gpr t 15 = 1 := by rw [et,ed]; rfl
  unfold dword
  rw [ok]
  rfl

end JobChannel.HTTPS.Agent.ProcessResults.Edit
