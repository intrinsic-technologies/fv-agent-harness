import Harness.Proofs.ProcessResultsStatPath
import Harness.Proofs.ResultErrorGuardSpec
import Harness.Proofs.ProcessResultsDeny

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 3200000

namespace JobChannel.HTTPS.Agent.ProcessResults.Stat
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared Harness.Spec.Headline
open ToolsEffects (body2000 body2000Found)
open _root_.JobChannel.Harness (literal)

variable {s t u : CPU}

private theorem statusArg (h : Binary.Site body2000 s 0x207a) :
    ∃ t, ToolsTrace.Cursor body2000 s t 0x207d ∧ gpr t = setReg (gpr s) 6 (gpr s 0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h.tracked 0x207d
    (mov_r64_r64_effect_step 0x10000207a 0x48 0xc6 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x10000207a 0x48 0xc6 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 6) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

private theorem slots (room : ToolsShared.Room s)
    (frame : Changed s.external t.external (errorFootprint s))
    (sp : stackPtr t = stackPtr s) : SavedSlots s t := by
  have reply : replyBufferAddr.toNat = 0x10002c200 := rfl
  have len : (0x10000c008 : Word).toNat = 0x10000c008 := rfl
  have flag : (0x10000c018 : Word).toNat = 0x10000c018 := rfl
  unfold ToolsShared.Room at room
  refine ⟨sp,?_,SameArgv.ofChange frame ?_⟩
  · intro off lo hi
    rw [sp]
    have pos := bump_nat (stackPtr s) off (by omega)
    unfold bump at pos
    exact frame.load _ _ (by omega)
      (by unfold errorFootprint resetFields Spills SpanAt; intros; omega)
  · unfold errorFootprint resetFields Spills SpanAt
    intros; omega

private theorem errorPush (h : Binary.Site body2000 s 0x207d)
    (w : DataWritable s (pushAddr s) 8) :
    ∃ a, ToolsTrace.Pushed s a 0x2270 (pcAt 0x2082) :=
  ToolsTrace.direct h w 0x2270 0x2082 0x1ee rfl rfl rfl rfl (by decide)

theorem guardedAt207d (err : GuardedErrorCall) : GuardedAt207d := by
  intro s name path v site buf room low msg value data clean len
  have addr : (0x10002c0d0 : Word).toNat = 0x10002c0d0 := rfl
  have src : ToolsArgs.CStringAt s 0x10002c0d0 path :=
    ⟨buf.image.bytes data (.inl (by simp only [List.length_append,List.length_singleton]; omega)),clean⟩
  obtain ⟨a,call⟩ := errorPush site (buf.image.write (.inr (by
    have sp := room.push
    unfold ToolsShared.Room at room
    omega)))
  obtain ⟨b,out,tail⟩ := err call (by decide) room low (.fit buf) msg value src len
  obtain ⟨t,pc,regs⟩ := failureStatus
    ⟨out.ready,out.rip,wide,out.buf.descriptor.image.code body2000Found⟩
  have frame : Changed s.external t.external (errorFootprint s) := by
    rw [pc.mem]; exact out.frame
  have sp : stackPtr t = stackPtr s := by
    change gpr t 4 = _
    rw [regs]; exact out.keep 4 (by decide)
  have off : ProcessTools.OffGate s := by rw [ProcessTools.OffGate,site.rip]; decide
  refine ⟨t,.cons off call.trace (tail.join (guardedLocal pc.route)),
    slots room frame sp,pc.toSite,out.buf.same pc.mem,?_⟩
  change (dword t 15 != 0) = false
  rw [dword,regs]
  rfl

theorem guardedAt207a (err : GuardedErrorCall) : GuardedAt207a := by
  intro s name path v site buf room low msg value data clean len
  obtain ⟨a,pc,regs⟩ := statusArg site
  have sp : stackPtr a = stackPtr s := by change gpr a 4 = _; rw [regs]; rfl
  have text : Resident a.external 0x10002c0d0 (path ++ [0]) := by rw [pc.mem]; exact data
  obtain ⟨t,route,out⟩ := guardedAt207d err (name := name) (v := v) pc.toSite
    (buf.same pc.mem) (by rw [ToolsShared.Room,sp]; exact room) (by rw [sp]; exact low)
    (by rw [regs]; exact msg) (by rw [regs]; exact value) text clean len
  exact ⟨t,(guardedLocal pc.route).join route,out.earlier (.same sp pc.mem)⟩

theorem failureAt207a (err : GuardedErrorCall) : FailureAt207a :=
  unguardFailure (guardedAt207a err)

end JobChannel.HTTPS.Agent.ProcessResults.Stat
