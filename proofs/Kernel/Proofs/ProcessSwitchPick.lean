import Kernel.Proofs.ProcessSwitch
import Kernel.Proofs.RunGuardFreshWide
import Kernel.Proofs.ScheduleRunRoundSelf
import Kernel.Proofs.SysTransitionQueued

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSwitch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open SlotModel.SysTransition (IssuedAt ScheduledAnswer ExitRecord FastResult procWord SavedFrame)
open SlotModel.Schedule (SameSlot)
open Assembly.Slice (PeerState PeerFrame fastImageFrame)
open RunGuardCold.Fresh (Pick WidePick)

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 450000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y z : PlatformState} {i : Fin 16} {j k l m n cost : Nat} {ip result ret : Addr}

theorem SavedIssue.scheduled (issued : IssuedAt w e (traceWith e sig b) j i ip)
    (ans : ScheduledAnswer w e (traceWith e sig b) j i result x)
    (ready : ProcessRun.field x i ProcessRun.lm.procStateOff = 1) (peers : PeerState i x) :
    SavedIssue w e sig b j i ip result 1 x :=
  ⟨issued,ans.answer.words,ans.pid i,(ProcessRun.field_load x i (off := 688) (by decide)).trans
    (congrArg UInt32.toBitVec ready),peers.mode⟩

theorem SavedIssue.pick (p : Pick w e sig b j n i ip result cost k x) :
    SavedIssue w e sig b j i ip result 1 x :=
  SavedIssue.scheduled p.call.start p.post.answer p.post.runnable p.post.peers

theorem SavedIssue.finishFast (s : SavedIssue w e sig b j i ip result 1 x) (hw : valid w)
    (actual : traceWith e sig b l = y) (last : CoveredPrefix e sig b l)
    (reads : ∀ v, Frame (UserState.Reads v) x.cpu.external y.cpu.external)
    (out : FastResult w x i ret (view x) y) (user : UserRun.AtUser w sig l i y) :
    Returned w e sig b j i ip result l y ∧ Frames i x y := by
  obtain ⟨_,restore,keep⟩ := out.copied hw
  have parked := (s.parked.restored restore).transfer keep
  obtain ⟨pc,fl,regs⟩ := out.issuedRegs s.issue s.words
  have pid := ProcessRun.role_eq (off := 692) (out.roles hw) i (by decide) (by decide)
  refine ⟨⟨last,actual,user,⟨s.issue,?_,pid.trans s.pid,parked.run,parked.mode⟩,pc,fl,regs⟩,
    fun _ ne => (PeerFrame.fast hw out ne).held,reads⟩
  refine RunGuardCold.Blocked.answerSaved ?_ s.words
  apply (fastImageFrame hw out i).mono
  intro p hp
  left
  left
  unfold SavedFrame at hp
  rw [Schedule.procTF_nat] at hp
  rw [RoleLoader.proc_nat]
  unfold Direct.Window at hp ⊢
  omega

theorem SavedIssue.fast (s : SavedIssue w e sig b j i ip result 1 x) (hw : valid w)
    (atK : traceWith e sig b k = x) (cov : CoveredPrefix e sig b k)
    (path : Span e sig (ExitRecord w e sig i (procWord i x.cpu.external 19)) k x l y)
    (out : FastResult w x i ret (view x) y) (user : UserRun.AtUser w sig l i y) :
    Returned w e sig b j i ip result l y ∧ Frames i x y := by
  obtain ⟨last,actual,_⟩ := path.traced atK cov
  exact s.finishFast hw actual last (out.reads hw (ExitRecord.path path)) out user

end Kernel.Proofs.Direct.ProcessSwitch
