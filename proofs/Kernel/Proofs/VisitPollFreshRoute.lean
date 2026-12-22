import Kernel.Proofs.ProcessRunDriverReplay
import Kernel.Proofs.VisitReadFreshEntry
import Kernel.Proofs.FamilyVectorsPollFreshRxCheck
import Kernel.Proofs.FamilyVectorsPollFreshRoute
import Kernel.Proofs.FamilyVectorsPollService

variable [Kernel.Proofs.NetworkConfig]

slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.SysTransition.History
  Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitPoll.Checked Safe.routePoll
slot_driver_framed_in Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitPoll.Checked
  Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitPoll Safe.routePoll

slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.SysTransition.History
  Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitPoll.Checked Safe.tail208488
slot_driver_framed_in Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitPoll.Checked
  Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitPoll Safe.tail208488

slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.SysTransition.History
  Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitPoll.Checked Safe.poll_handler
slot_driver_framed_in Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitPoll.Checked
  Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitPoll Safe.poll_handler

slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.SysTransition.History
  Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitPoll.Checked Safe.poll_dispatch
slot_driver_framed_in Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitPoll.Checked
  Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitPoll Safe.poll_dispatch

slot_driver_checked_in Kernel.Proofs.Direct.RunGuardCold.Fresh
  Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitPoll.Checked routedPoll
slot_driver_framed_in Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitPoll.Checked
  Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitPoll routedPoll

namespace Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitPoll
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.NetRun.DenialVisit
open Kernel.Proofs.Direct.SlotModel.SysTransition
open Kernel.Proofs.Direct.SlotModel.Borrow.Poll (pollJ)
open Assembly.Slice (LaterUser)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b h c : PlatformState} {j k l t : Nat} {i : Fin 16} {ip : Addr}

theorem serviceRequest (hw : valid w) (cov : CoveredPrefix e sig b k)
    (atK : traceWith e sig b k = h)
    (req : Transport.request FsRun.lm pin (traceWith e sig b) j k 30)
    (path : Span e sig (PollTickX w e sig b (pollJ 0)) k h t (traceWith e sig b t)) :
    Transport.request FsRun.lm pin (traceWith e sig b) j t 30 := by
  refine VisitRead.requestSpan cov atK req path ?_
  intro u a d o tick
  have code : CodeCheck (fun _ => False) (pollJ 0) w e sig (WithRx (TameKc PhysKeep e sig))
        u a d o ∨ SlotModel.NetRun.Ready.PhaseEdge w e sig u a d o := by
    rcases tick.2 with r | s | p
    · exact .inl r.physR
    · exact .inl s.phys
    · exact .inr p.1
  rcases code with chk | sample
  · have step := (CodeCheck.control chk).1
    have fr := PipeEffects.frame hw step
      (fun p v mem hp => (CodeCheck.check chk).1.1 p v mem (PhysKeep.ofPassive hp))
    exact ⟨fr.mono fun _ hp => .inl hp,step.kept.root,step.priv.2⟩
  · exact ⟨(phaseSample sample).frame hw |>.mono fun _ hp => .inl hp,
      sample.root,sample.priv.2⟩

theorem replyTransfer (src : LaterUser w e sig b j (traceWith e sig b j) i)
    (nr : regRax (traceWith e sig b j).cpu = 30)
    (rp : RepliedW w e sig b j i ip l c) (atL : traceWith e sig b l = c) :
    Transfer (traceWith e sig b) j l := by
  obtain ⟨_,_,_,ent,_,_,keep,_⟩ := rp.route
  have fr : Frame (FreshKeepW i) (traceWith e sig b j).cpu.external c.cpu.external :=
    (ent.frame.mono fun _ hp => hp.1.1).trans keep
  exact transferHeld src (by rw [nr]; decide) atL rp.ready.core.priv
    ((FreshKeepW.guards fr).mono fun _ hp => .inr hp) (fun _ ne => FreshKeepW.held fr ne)

end Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitPoll
