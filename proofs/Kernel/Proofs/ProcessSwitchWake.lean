import Kernel.Proofs.RunGuardFreshAnswer
import Kernel.Proofs.VisitWriteFreshStore
import Kernel.Proofs.ScheduleRunParkAdvanceTrace
import Kernel.Proofs.UserStateMapped

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSwitch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.PageTable
open RunGuardCold
open SlotModel.Schedule (stateWord modeAddr Parked ParkedBytes HeldBytes held_answer
  WakeOutside wakeRam wake_outside Rechecked roundSlot)
open SlotModel.SysTransition (IssuedAt AnswerWords BlockedAt procWord stateCell state_field
  raxCell rax_field)
open ProcessRun (field field_load fieldAddr field_nat lm)

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

structure SavedIssue (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j : Nat) (i : Fin 16) (ip result : Addr)
    (status : BitVec 32) (x : PlatformState) : Prop where
  issue : IssuedAt w e (traceWith e sig b) j i ip
  words : AnswerWords i (view (traceWith e sig b (j+1))) result x.cpu.external
  pid : field x i lm.procPidOff = field (traceWith e sig b j) i lm.procPidOff
  state : stateWord x.cpu.external i = status
  mode : memLoad x.cpu.external (modeAddr i) 32 = 0

structure Frames (i : Fin 16) (x y : PlatformState) : Prop where
  peer : ∀ v, v ≠ i → Frame (HeldBytes v) x.cpu.external y.cpu.external
  reads : ∀ v, Frame (UserState.Reads v) x.cpu.external y.cpu.external

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y z a : PlatformState} {j k l m t n first : Nat} {i v : Fin 16}
  {ip result ret r : Addr} {status : BitVec 32} {u : Option (Fin 16)} {idle flag : Bool}

omit [Kernel.Proofs.NetworkConfig] in
theorem Frames.trans (f : Frames i x y) (g : Frames i y z) : Frames i x z :=
  ⟨fun q ne => (f.peer q ne).trans (g.peer q ne),fun q => (f.reads q).trans (g.reads q)⟩

theorem SavedIssue.held (s : SavedIssue w e sig b j i ip result status x)
    (fr : Frame (HeldBytes i) x.cpu.external y.cpu.external) :
    SavedIssue w e sig b j i ip result status y := by
  have kept := fr.mono (Q := ParkedBytes i) fun _ hp => HeldBytes.ofParked hp
  refine ⟨s.issue,held_answer fr s.words,?_,(kept.load (n := 32) (ParkedBytes.state i)).trans s.state,
    (kept.load (n := 32) (ParkedBytes.mode i)).trans s.mode⟩
  refine Eq.trans ?_ s.pid
  exact UInt32.toBitVec_inj.mp ((field_load y i (off := 692) (by decide)).symm.trans
    ((kept.load (n := 32) (ParkedBytes.processId i)).trans (field_load x i (off := 692) (by decide))))

theorem Frames.saved (f : Frames i x y) (ne : v ≠ i)
    (s : SavedIssue w e sig b j v ip result status x) :
    SavedIssue w e sig b j v ip result status y :=
  s.held (f.peer v ne)

theorem SavedIssue.parked (s : SavedIssue w e sig b j i ip result 1 x) :
    Parked i (field (traceWith e sig b j) i lm.procPidOff).toBitVec result x.cpu.external :=
  ⟨s.state,(field_load x i (off := 692) (by decide)).trans (congrArg UInt32.toBitVec s.pid),
    s.words.result.read,s.mode⟩

theorem SavedIssue.atReply (issue : IssuedAt w e (traceWith e sig b) j i ip)
    (rp : Fresh.Replied w e sig b j i ip k x) (p : Blocked.Ready w e sig b i j k x) :
    SavedIssue w e sig b j i ip (regRax (traceWith e sig b j).cpu) 1 x := by
  obtain ⟨_,d,_,entry,_,_,keep,_,_,_,_,words⟩ := rp.route
  have guards := Fresh.FreshKeep.guards
    ((entry.frame.mono (Q := Fresh.FreshKeep i) fun _ hp => hp.1).trans keep)
  refine ⟨issue,?_,ProcessRun.role_eq (off := 692) (guards.mono fun _ hp => .inr hp) i
    (by decide) (by decide),p.runnable,p.peers.mode⟩
  have regs : (view d).regs = (view (traceWith e sig b (j+1))).regs := entry.regs
  intro q hq
  have word := words q hq
  rw [regs] at word
  by_cases ax : q = 14
  · subst q
    have saved : procWord i x.cpu.external 14 =
        SlotModel.SysTransition.trapWord (view (traceWith e sig b (j+1))).regs 14 := word.read
    rw [ite_eq_left rfl,← p.retry.ax,saved]
    exact word
  rw [ite_eq_right ax]
  exact word

omit [Kernel.Proofs.NetworkConfig] in
private theorem outsidePid (fr : Frame (WakeOutside i) x.cpu.external y.cpu.external) :
    field y i lm.procPidOff = field x i lm.procPidOff := by
  refine UInt32.toBitVec_inj.mp ((field_load y i (off := 692) (by decide)).symm.trans
    ((fr.load (n := 32) ?_).trans (field_load x i (off := 692) (by decide))))
  have area := ParkedBytes.processId i
  refine ⟨area.1,area.2.1,fun p lo hi => ⟨(area.2.2 p lo hi).input,?_⟩⟩
  have := field_nat i (off := 692) (by decide)
  have := field_nat i (off := 688) (by decide)
  have := SlotModel.SysTransition.rax_nat i
  unfold Window
  omega

theorem SavedIssue.block (s : SavedIssue w e sig b j i ip result 1 x)
    (store : BlockedAt i x y) : SavedIssue w e sig b j i ip result 2 y := by
  have fr := Blocked.blockOutside store.stored
  exact ⟨s.issue,Blocked.answerSaved (store.savedFrame i) s.words,
    (outsidePid fr).trans s.pid,
    (field_load y i (off := 688) (by decide)).trans (congrArg UInt32.toBitVec store.state),
    (fr.load (n := 32) (Blocked.modeWake i)).trans s.mode⟩

theorem Frames.block (src : SlotModel.Ready w e x) (dst : SlotModel.Ready w e y)
    (path : Span e sig (Blocked.Tick w e sig) k x l y) (store : BlockedAt i x y) :
    Frames i x y := by
  have fr := Blocked.blockOutside store.stored
  have steps := path.map (Q := SlotModel.KernelChecked w e sig) fun _ _ _ _ _ step => step.kernel
  refine ⟨fun _ ne => (ParkWake.other fr ne).held,?_⟩
  rintro q p (slot | page | desc)
  · exact SlotModel.NanoTime.slot_frame (steps.map fun _ _ _ _ _ s => s.checked) src dst q p slot
  · exact ParkWake.boot fr p page.1
  exact (UserRun.TableFrame.block steps).fields p desc

theorem blockTrace (issue : IssuedAt w e (traceWith e sig b) j i ip)
    (rp : Fresh.Replied w e sig b j i ip k x) (p : Blocked.Ready w e sig b i j k x) :
    Resume.PlanCost e sig (Fresh.VisitWrite.BlockTick w e sig) 16 k x (fun l y =>
      ParkedCaller w e sig b i l y ∧
      SavedIssue w e sig b j i ip (regRax (traceWith e sig b j).cpu) 2 y ∧ Frames i x y) := by
  have run : memLoad x.cpu.external (stateCell i) 32 = 1 := by
    rw [state_field]
    exact p.runnable
  have nr : memLoad x.cpu.external (raxCell i) 64 ≠ 6 := by
    rw [rax_field]
    change procWord i x.cpu.external 14 ≠ 6
    rw [p.retry.ax]
    intro six
    have el := p.retry.eligible
    rw [six] at el
    revert el
    unfold Assembly.Slice.RetryNumber
    decide
  apply (Fresh.VisitWrite.blockPlan (sig := sig) (l := k) p.boot.2.1 p.selected p.reply
    p.ret run p.block nr).history.weaken
  rintro l y ⟨path,_,sel,kept,data,store⟩
  have raw := path.map (Q := Blocked.Tick w e sig) fun _ _ _ _ _ s => s.raw
  have mx := raw.fold (fun _ z => z.cpu.MXCSR = x.cpu.MXCSR) rfl
    fun _ _ _ _ prev _ hit => hit.mxcsr.trans prev
  exact ⟨Blocked.scanBlocked p.waitingScan raw sel kept data mx store p.runnable p.saved p.retry,
    (SavedIssue.atReply issue rp p).block store,Frames.block p.selected.ready sel.ready raw store⟩

theorem SavedIssue.retry (s : SavedIssue w e sig b j i ip result 2 x)
    (h : ParkHandler w e sig b u ret idle first n flag k x t a)
    (out : ParkReturn w e sig b u ret idle flag (procWord (roundSlot first n) x.cpu.external 14)
      t a m l y)
    (done : SlotModel.FaultDispatch.RetryRestoredAt w e idle first n ret flag u y z) :
    SavedIssue w e sig b j i ip result 2 z := by
  have pre := ParkOutside.peer (h.outside.mono fun _ hp => ParkOutside.dispatch idle hp) i
  have post := ParkOutside.peer (done.frame.mono fun _ hp => ParkOutside.retry idle hp) i
  have live : Transport.live lm a i :=
    (SlotModel.ProcessRun.Orphan.frame_live (c := a) (.refl _) i).mpr (.inr (pre.state.trans s.state))
  exact s.held ((pre.trans (out.preserved i live)).trans post).held

theorem SavedIssue.wake (s : SavedIssue w e sig b j i ip result 2 x)
    (fr : Frame Inputs (wakeRam x.cpu.external i r) y.cpu.external) :
    SavedIssue w e sig b j i ip r 1 y :=
  ⟨s.issue,ParkWake.answer fr s.words,(outsidePid (wake_outside fr)).trans s.pid,ParkWake.run fr,
    ((wake_outside fr).load (n := 32) (Blocked.modeWake i)).trans s.mode⟩

theorem Frames.wakeTick {o : StepObs} (hw : valid w) (hit : ParkWakeTick i w e sig k x y o) :
    Frames i x y := by
  refine ⟨fun _ ne => (ParkWake.other hit.outside ne).held,?_⟩
  rintro q p (slot | page | desc)
  · exact hit.step.1.slot hw q p slot
  · exact ParkWake.boot hit.outside p page.1
  exact hit.step.1.descriptors.fields p desc

theorem Frames.wake (hw : valid w) (path : Span e sig (ParkWakeTick i w e sig) k x l y) :
    Frames i x y :=
  path.fold (fun _ z => Frames i x z) ⟨fun _ _ => .refl _,fun _ => .refl _⟩
    fun _ _ _ _ prev _ hit => prev.trans (.wakeTick hw hit)

theorem SavedIssue.wakeTrace
    (s : SavedIssue w e sig b j (roundSlot first n) ip result 2 x)
    (h : ParkFacts w e sig b u ret false k x)
    (hit : Rechecked idle first n ret 0x2085e3 (view x)) :
    Resume.PlanCost e sig (ParkWakeTick (roundSlot first n) w e sig) 2 k x (fun l y =>
      ParkFacts w e sig b u ret false l y ∧ Rechecked idle first n ret 0x2085f0 (view y) ∧
      Span e sig (ParkWakeTick (roundSlot first n) w e sig) k x l y ∧ k+2 ≤ l ∧
      Frame Inputs (wakeRam x.cpu.external (roundSlot first n) x.cpu.GPR[0]) y.cpu.external ∧
      SavedIssue w e sig b j (roundSlot first n) ip x.cpu.GPR[0] 1 y ∧
      Frames (roundSlot first n) x y) := by
  apply (h.wakeTrace hit s.state).history.weaken
  rintro l y ⟨path,len,after,fr,next⟩
  exact ⟨after,next,path,len,fr,s.wake fr,Frames.wake h.boot.1 path⟩

theorem Frames.scan (hw : valid w) (path : Span e sig (ParkScanTick w e sig u) k x l y)
    (fr : Frame ParkOutside x.cpu.external y.cpu.external) (q : Fin 16) :
    Frames q x y := by
  have log := path.map (Q := Schedule.TrapSwitchCheck w e sig u)
    fun _ _ _ _ _ step => step.root.1.1.1
  refine ⟨fun v _ => (ParkOutside.peer fr v).held,?_⟩
  rintro v p (slot | page | desc)
  · refine log.fold (fun _ z => peek z.cpu.external p = peek x.cpu.external p) rfl ?_
    rintro _ _ _ _ old _ (trap | sw)
    · exact (trap.slot hw v p slot).trans old
    exact (sw.stable p (SlotModel.NanoTime.slot_outside hw v p slot).1).trans old
  · exact (ParkOutside.peer fr v).held p (.inl page.1)
  exact (parkRootTables log).fields p desc

open SlotModel.Schedule (retryWrite retryCheckCost RetryFrame scanTop)

theorem SavedIssue.checkWakeTrace
    (s : SavedIssue w e sig b j (roundSlot first n) ip result 2 x)
    (h : ParkFacts w e sig b u ret false k x)
    (cursor : RetryFrame idle first n ret (view x))
    (pc : x.cpu.RIP = 0x2085c2) (sp : x.cpu.GPR[4] = scanTop idle) :
    Resume.PlanCost e sig (ParkAdvanceTick (roundSlot first n) w e sig)
      (retryCheckCost x.cpu.external (roundSlot first n) +
        if retryWrite x.cpu.external (roundSlot first n) x.cpu.GPR[0] then 2 else 0)
      k x (fun l y => ParkFacts w e sig b u ret false l y ∧
        Rechecked idle first n ret 0x2085f0 (view y) ∧ Frames (roundSlot first n) x y ∧
        if retryWrite x.cpu.external (roundSlot first n) x.cpu.GPR[0] then
          Frame Inputs (wakeRam x.cpu.external (roundSlot first n) x.cpu.GPR[0]) y.cpu.external ∧
          SavedIssue w e sig b j (roundSlot first n) ip x.cpu.GPR[0] 1 y
        else Frame Inputs x.cpu.external y.cpu.external ∧
          SavedIssue w e sig b j (roundSlot first n) ip result 2 y) := by
  have plan := (h.recheckTrace cursor pc sp).history.map
    (Q := ParkAdvanceTick (roundSlot first n) w e sig) fun _ _ _ _ _ step => .inl ⟨some 0,step⟩
  apply plan.bind (m := if retryWrite x.cpu.external (roundSlot first n) x.cpu.GPR[0] then 2 else 0)
  rintro t a ⟨path,_,ha,fr,hit,ax⟩
  have frames := Frames.scan h.boot.1 path (fr.mono fun _ hp => hp.1) (roundSlot first n)
  have pending := s.held (y := a) (fr.mono fun _ hp => hp.input)
  by_cases write : retryWrite x.cpu.external (roundSlot first n) x.cpu.GPR[0]
  · rw [ite_eq_left write] at hit
    rw [ite_eq_left write]
    apply ((pending.wakeTrace ha hit).map (Q := ParkAdvanceTick (roundSlot first n) w e sig)
      fun _ _ _ _ _ step => .inr step).weaken
    rintro l y ⟨after,next,_,_,mem,saved,kept⟩
    rw [ax] at mem saved
    refine ⟨after,next,frames.trans kept,?_⟩
    rw [ite_eq_left write]
    exact ⟨((fr.storeBoth _ _).storeBoth _ _).trans mem,saved⟩
  rw [ite_eq_right write] at hit
  rw [ite_eq_right write]
  apply Resume.PlanCost.here
  refine ⟨ha,hit,frames,?_⟩
  rw [ite_eq_right write]
  exact ⟨fr,pending⟩

end Kernel.Proofs.Direct.ProcessSwitch
