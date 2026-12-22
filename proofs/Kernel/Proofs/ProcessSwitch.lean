import Kernel.Proofs.ScheduleRunParkInstallLog
import Kernel.Proofs.ProcessSwitchReturn
import Kernel.Proofs.RunGuardPhysicalRestore
import Kernel.Proofs.FlowCertAssemblyPeerRestore
import Kernel.Proofs.ProcessSwitchWake
import Kernel.Proofs.AssemblySliceCostPeer
import Kernel.Proofs.SysTransitionPidPending
import Kernel.Proofs.UserStateMapped

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.PageTable
open Schedule (cell stackTF)
open SysTransition (fetchedFlags sanitize returnFlags savedRegs_get)
open SlotModel.Schedule (held_answer HeldBytes)
open SlotModel.SysTransition (AnswerWords FastResult IssuedAt heldOther trapWord)
open ProcessRun (field field_load lm)

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {x y : PlatformState} {s : TraceStates} {t a : View} {i u : Fin 16}
  {ret ip addr result f : Addr} {j k l n : Nat}

namespace SlotModel.SysTransition

theorem FastResult.answerRegs (out : FastResult w x i ret t y)
    (words : AnswerWords i a result t.ram) (g : Nat) (hg : g < 16) :
    y.cpu.GPR[g] = if g = 0 then result else
      if g = 11 then sanitize a.regs[11] else a.regs[g] := by
  obtain ⟨_,_,reload,_,done⟩ := out.last
  obtain ⟨z,copy,prep⟩ := reload.copied
  have word (b : Nat) (hb : b < 22) : memLoad z.ram (cell stackTF b) 64 =
      if b = 14 then result else trapWord a.regs b :=
    (copy.words b hb).read.trans (words b hb).read
  rw [done.regs]
  have cases : g = 0 ∨ g = 1 ∨ g = 2 ∨ g = 3 ∨ g = 4 ∨ g = 5 ∨ g = 6 ∨ g = 7 ∨
      g = 8 ∨ g = 9 ∨ g = 10 ∨ g = 11 ∨ g = 12 ∨ g = 13 ∨ g = 14 ∨ g = 15 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prep.regs.r0.trans (word 14 (by decide))
  · exact prep.regs.r1.trans (word 17 (by decide))
  · exact prep.regs.r2.trans (word 11 (by decide))
  · exact prep.regs.r3.trans (word 13 (by decide))
  · exact prep.regs.r4.trans (word 20 (by decide))
  · exact prep.regs.r5.trans (word 8 (by decide))
  · exact prep.regs.r6.trans (word 10 (by decide))
  · exact prep.regs.r7.trans (word 9 (by decide))
  · exact prep.regs.r8.trans (word 7 (by decide))
  · exact prep.regs.r9.trans (word 6 (by decide))
  · exact prep.regs.r10.trans (word 5 (by decide))
  · exact prep.regs.r11.trans (congrArg sanitize (word 19 (by decide)))
  · exact prep.regs.r12.trans (word 3 (by decide))
  · exact prep.regs.r13.trans (word 2 (by decide))
  · exact prep.regs.r14.trans (word 1 (by decide))
  · exact prep.regs.r15.trans (word 0 (by decide))

theorem FastResult.issuedRegs (out : FastResult w x i ret t y)
    (issue : IssuedAt w e s j i ip)
    (words : AnswerWords i (view (s (j+1))) result t.ram) :
    y.cpu.RIP = regRcx (s (j+1)).cpu ∧
    y.cpu.RFLAGS = returnFlags (sanitize (fetchedFlags (s j).cpu.RFLAGS)) ∧
    ∀ (g : Nat) (_ : g < 16), y.cpu.GPR[g] = if g = 0 then result else
      if g = 1 then regRcx (s (j+1)).cpu else
      if g = 11 then sanitize (fetchedFlags (s j).cpu.RFLAGS) else (s j).cpu.GPR[g] := by
  have regs := issue.origin.regs
  obtain ⟨pc,fl,_,_⟩ := words.user (s j).cpu regs
  have rcx : regRcx (s (j+1)).cpu = ip :=
    (congrArg (·[1]) regs).trans (Direct.SysTransition.saved_arguments (s j).cpu ip).2.1
  rw [rcx]
  refine ⟨out.frame.1.trans pc,?_,?_⟩
  · rw [out.frame.2.2,fl]
  intro g hg
  rw [out.answerRegs words g hg,regs,savedRegs_get,savedRegs_get]
  by_cases h : g = 11
  · subst g
    rfl
  simp [h]

theorem FastResult.roles (out : FastResult w x i ret (view x) y) (hw : valid w) :
    Frame ProcessRun.RoleBytes x.cpu.external y.cpu.external := by
  obtain ⟨_,restore,keep⟩ := out.copied hw
  exact restore.roles.trans (keep.mono fun _ hp => .inl (ProcessRun.role_workspace hp))

end SlotModel.SysTransition

namespace SlotModel

theorem ExitStep.slot {o : StepObs} (step : ExitStep w e sig i f k x y o)
    (hw : valid w) (v : Fin 16) :
    Frame (c6iMetalLayout.slotRange v).contains x.cpu.external y.cpu.external := by
  rcases step with (pause | ⟨_,retire⟩) | last
  · exact pause.stable.mono fun p hp => (NanoTime.slot_outside hw v p hp).1
  · obtain ⟨_,issue,svc⟩ := retire.bus
    have cpu := issue.frame
    rw [(raised_fields (sig k) x).2.2.2.2.1] at cpu
    exact (cpu.mono fun p hp => (NanoTime.slot_outside hw v p hp).2).trans
      (svc.frame.mono fun p hp => (NanoTime.slot_outside hw v p hp).1.2)
  · exact last.stable.mono fun p hp => (NanoTime.slot_outside hw v p hp).1

theorem SysTransition.FastResult.reads (out : FastResult w x i ret (view x) y)
    (hw : valid w) (path : Span e sig (ExitStep w e sig i f) k x l y) (v : Fin 16) :
    Frame (UserState.Reads v) x.cpu.external y.cpu.external := by
  obtain ⟨_,restore,keep⟩ := out.copied hw
  rintro p (slot | page | desc)
  · exact path.fold (fun _ z => peek z.cpu.external p = peek x.cpu.external p)
      rfl fun _ _ _ _ old _ step => (step.slot hw v p slot).trans old
  · exact (keep p (Inputs.tables page.1)).trans (restore.tables p page.1)
  · exact (ExitStep.tables path).fields p desc

end SlotModel

theorem UserRun.UserEdge.peerReads {b : PlatformState} {o : StepObs}
    (step : UserRun.UserEdge w e sig b u k x y o) (ne : i ≠ u) :
    Frame (UserState.Reads i) x.cpu.external y.cpu.external := by
  rintro p (slot | page | desc)
  · exact step.frame p (.inr (.inr (.inr (.inr ⟨i,ne,slot⟩))))
  · exact step.frame p (.inr (.inr (.inl page.1)))
  · exact step.frame p (.inr (.inl ⟨desc.1,Nat.lt_of_lt_of_le desc.2 (by decide)⟩))

namespace Assembly.Slice

theorem SavedVisit.held {v : Fin 16} (out : SavedVisit w e sig u i ret addr n k x l y)
    (ne : v ≠ i) : Frame (HeldBytes v) x.cpu.external y.cpu.external := by
  obtain ⟨_,_,_,_,change,_,_,done⟩ := out.history
  obtain ⟨_,restore,keep⟩ := done.copied change.selected.ready.world
  exact ((change.held v).trans (heldOther restore (Ne.symm ne))).trans
    (keep.mono fun _ hp => hp.input)

theorem SavedVisit.reads (out : SavedVisit w e sig u i ret addr n k x l y) (v : Fin 16) :
    Frame (UserState.Reads v) x.cpu.external y.cpu.external := by
  obtain ⟨_,_,path,_,change,tail,_,done⟩ := out.history
  refine Frame.trans ?_ (done.reads change.selected.ready.world
    (SlotModel.SysTransition.ExitRecord.path tail) v)
  have kept := change.preserved v
  rintro p (slot | page | desc)
  · exact kept.slot p slot
  · exact kept.held p (.inl page.1)
  · have tables := path.fold (fun _ z => UserRun.TableFrame x z) (Frame.refl _)
      fun _ _ _ _ prev _ step => prev.trans step.1.1.check.descriptors
    exact tables.fields p desc

theorem SavedVisit.pid (out : SavedVisit w e sig u i ret addr n k x l y) (v : Fin 16) :
    field y v lm.procPidOff = field x v lm.procPidOff := by
  obtain ⟨_,z,_,_,change,_,_,done⟩ := out.history
  have fr := done.roles change.selected.ready.world
  have step : field y v lm.procPidOff = field z v lm.procPidOff :=
    ProcessRun.role_eq fr v (by decide) (by decide)
  refine step.trans (UInt32.toBitVec_inj.mp ?_)
  have kept := (change.held v).mono (Q := SlotModel.Schedule.ParkedBytes v)
    fun _ hp => SlotModel.Schedule.HeldBytes.ofParked hp
  exact (field_load z v (off := 692) (by decide)).symm.trans
    ((kept.load (n := 32) (SlotModel.Schedule.ParkedBytes.processId v)).trans
      (field_load x v (off := 692) (by decide)))

open RunGuardCold (ParkInstallTick)
open SlotModel.Schedule (PeerChanged)
open SlotModel.SysTransition (procWord SavedFrame)

theorem SavedVisit.answerWords {v : Fin 16}
    (out : SavedVisit w e sig u i ret addr n k x l y)
    (words : AnswerWords v a result x.cpu.external) :
    AnswerWords v a result y.cpu.external := by
  obtain ⟨_,_,_,_,change,_,_,done⟩ := out.history
  refine RunGuardCold.Blocked.answerSaved ?_ (held_answer (change.held v) words)
  apply (fastImageFrame change.selected.ready.world done v).mono
  intro p hp
  left
  left
  unfold SavedFrame at hp
  rw [Schedule.procTF_nat] at hp
  rw [RoleLoader.proc_nat]
  unfold Direct.Window at hp ⊢
  omega

theorem SavedVisit.frames (out : SavedVisit w e sig u i ret addr n k x l y) :
    ProcessSwitch.Frames i x y :=
  ⟨fun _ ne => out.held ne,out.reads⟩

end Assembly.Slice
end Kernel.Proofs.Direct

namespace Kernel.Proofs.Direct.ProcessSwitch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open SysTransition (fetchedFlags sanitize returnFlags)
open SlotModel.Schedule (HeldBytes held_answer)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {x y : PlatformState} {i u : Fin 16} {ret ip addr result : Addr} {j k l n : Nat}

open Assembly (User)
open Assembly.Slice (SavedVisit PeerFrame)
open RunGuardCold (ParkFacts ParkWakeTick ParkScanTick ParkOutside)
open SlotModel.Schedule (wakeRam)

variable {b d z c : PlatformState} {m t : Nat} {status : BitVec 32}
  {owner dest : Option (Fin 16)} {outer : Addr}

theorem SavedIssue.peerUser (s : SavedIssue w e sig b j i ip result status x)
    (src : User w e sig b k x u)
    (path : Span e sig (UserRun.UserEdge w e sig b u) k x l y) (ne : i ≠ u) :
    SavedIssue w e sig b j i ip result status y ∧
    ∀ q, q ≠ u → Frame (UserState.Reads q) x.cpu.external y.cpu.external := by
  refine ⟨s.held (PeerFrame.user src path ne).held,?_⟩
  intro q other
  exact path.fold (fun _ z => Frame (UserState.Reads q) x.cpu.external z.cpu.external) (.refl _)
    fun _ _ _ _ old _ step => old.trans (step.peerReads other)

structure Returned (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j : Nat) (i : Fin 16) (ip result : Addr)
    (l : Nat) (y : PlatformState) : Prop where
  covered : CoveredPrefix e sig b l
  actual : traceWith e sig b l = y
  user : UserRun.AtUser w sig l i y
  saved : SavedIssue w e sig b j i ip result 1 y
  rip : y.cpu.RIP = regRcx (traceWith e sig b (j+1)).cpu
  flags : y.cpu.RFLAGS = returnFlags (sanitize (fetchedFlags (traceWith e sig b j).cpu.RFLAGS))
  regs : ∀ (g : Nat) (_ : g < 16), y.cpu.GPR[g] = if g = 0 then result else
    if g = 1 then regRcx (traceWith e sig b (j+1)).cpu else
    if g = 11 then sanitize (fetchedFlags (traceWith e sig b j).cpu.RFLAGS)
    else (traceWith e sig b j).cpu.GPR[g]

theorem SavedIssue.visit (s : SavedIssue w e sig b j i ip result 1 x)
    (atK : traceWith e sig b k = x) (cov : CoveredPrefix e sig b k)
    (out : SavedVisit w e sig u i ret addr n k x l y) :
    Returned w e sig b j i ip result l y ∧ Frames i x y := by
  obtain ⟨_,_,path,_,change,tail,_,done⟩ := out.history
  obtain ⟨covered,actual,_⟩ := path.traced atK cov
  obtain ⟨last,endAt,_⟩ := tail.traced actual covered
  obtain ⟨_,restore,keep⟩ := done.copied change.selected.ready.world
  have parked := ((change.parked s.parked).restored restore).transfer keep
  obtain ⟨pc,fl,regs⟩ := done.issuedRegs s.issue (held_answer (change.held i) s.words)
  exact ⟨⟨last,endAt,out.user,⟨s.issue,out.answerWords s.words,(out.pid i).trans s.pid,
    parked.run,parked.mode⟩,pc,fl,regs⟩,out.frames⟩

end Kernel.Proofs.Direct.ProcessSwitch
