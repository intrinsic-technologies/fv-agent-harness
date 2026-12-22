import Kernel.Proofs.UserCopyFaultDecision
import Kernel.Proofs.UserCopyFaultLoad
import Kernel.Proofs.UserCopyParkPhysical
import Kernel.Proofs.RunGuardPhysicalFaultQueue

variable [Kernel.Proofs.NetworkConfig]

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

copy_plain_replay Kernel.Proofs.CopyReap [
  Kernel.Proofs.Direct.RunGuardCold.ScanLog.Mark => Kernel.Proofs.Direct.CopyGuard.ScanMark,
  Kernel.Proofs.Direct.RunGuardCold.ScanLog.Cert => Kernel.Proofs.Direct.CopyGuard.ScanCert,
  Kernel.Proofs.Direct.RunGuardCold.ScanLog.stamp => Kernel.Proofs.Direct.CopyGuard.scanStamp,
  Kernel.Proofs.Direct.RunGuardCold.ScanLog.followTrap => Kernel.Proofs.Direct.CopyGuard.followTrap
] in Kernel.Proofs.Direct.RunGuardCold.Vacant.enterTrace

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Assembly.Slice (CheckedTick)
open NetRun.DenialVisit (QueueCut AtCut PhysicalEntry ServiceVisits VisitInvariant Scanned
  Waiting UsingSlot cleanupWaiting using_of_user)
open SlotModel.Schedule (HeldBytes)
open UserFault (Hardware)
open CopyGuard (PhysicalPlan WithNoEntry)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c d : PlatformState} {k t amount l : Nat} {i : Fin 16} {v : Int} {hv : Hardware v}

theorem FaultDecision.checkedVisitQueue
    (out : FaultDecision w e sig b k (traceWith e sig b k) (traceWith e sig b (k+1)) i amount t c)
    (ent : PhysicalEntry ServiceVisits w e sig b k i)
    (hist : FaultHistory w e sig b k (traceWith e sig b (k+1)) i t c)
    (cut : AtCut VisitInvariant w e sig b k t c) (prior : ParkLocal (traceWith e sig b) t c)
    (queue : QueueCut e sig b t c) :
    PhysicalPlan VisitInvariant w e sig b (fun l z =>
      FaultVisit w e sig b (traceWith e sig b k) k l z ∧ ParkLocal (traceWith e sig b) l z ∧
      QueueCut e sig b l z) t c := by
  have user := using_of_user ent.src.user.cpu
  have keep (u : Fin 16) (wu : Waiting (traceWith e sig b k) u)
      (away : ¬ UsingSlot (traceWith e sig b k) u) : Waiting c u :=
    cleanupWaiting out user wu away
  have common := out.commons hist ent.here ent.src ent.tr ent.log rfl
  have scan := out.waiting ent.here ent.src ent.tr ent.log rfl common
  have facts := scan.parkFacts (fun _ same => by contradiction)
  rcases out.choice with ⟨ret,last⟩ | ⟨slot,first,choice⟩
  · have vac := out.vacant cut.boot last
    have path := CopyGuard.NoPlan.map (Q := ParkScanTick w e sig none)
      (Kernel.Proofs.CopyReap.Kernel.Proofs.Direct.RunGuardCold.Vacant.enterTrace vac ret)
      fun _ _ _ _ _ s => Or.inl s
    refine ⟨10,by decide,(CopyGuard.scanQueuePlan prior cut facts path queue).weaken ?_⟩
    rintro q f ⟨⟨⟨vac',poll⟩,moved⟩,nextQ⟩
    refine ⟨⟨Or.inl (.inr ⟨vac'.ctx.ready.core.priv,poll.pc,Or.inl (Or.inl ⟨vac',_,poll⟩)⟩),?_⟩,
      moved,nextQ⟩
    intro u wu away _
    have ne : u ≠ i := fun same => away (same ▸ user)
    exact absurd ((SlotModel.ProcessRun.Orphan.frame_live
      (c := traceWith e sig b k) (.refl _) u).mpr (.inl wu.1)) (last u ne)
  rcases choice with ⟨wait,atRetry,sp,stack⟩ | ⟨running,pick⟩
  · have hit := out.waitingRetry first wait atRetry sp stack
    have plan := CopyGuard.scanQueuePlan prior cut facts
      (Kernel.Proofs.CopyScan.Kernel.Proofs.Direct.RunGuardCold.ParkFacts.retryTrace facts hit rfl) queue
    refine ⟨_,by omega,plan.weaken ?_⟩
    rintro l z ⟨⟨⟨fr,_,entry,before⟩,moved⟩,nextQ⟩
    refine ⟨⟨.inr ⟨_,_,_,_,_,_,entry,before⟩,?_⟩,moved,nextQ⟩
    intro u wu away _
    have held : Frame (HeldBytes u) c.cpu.external z.cpu.external :=
      fr.mono fun _ hp => ⟨hp.input,SlotModel.NetRun.Denial.held_outside u hp (by decide) (by decide)⟩
    exact NetRun.DenialVisit.Answer.kernel entry.facts.ready.core.priv
      (waitingHeld held (keep u wu away))
  · obtain ⟨n,len,load⟩ := CopyGuard.loadTrace scan (.inl rfl) out.ctx (.inl pick) running
    have path := load.map (Q := WithNoEntry (ParkScanTick w e sig none))
      fun _ _ _ _ _ s => ⟨.inl s.1,s.2⟩
    refine CopyGuard.parkContinue cut scan.seen ⟨n,by omega,CopyGuard.scanQueuePlan prior cut facts path queue⟩ ?_
    rintro l a atLoad _ ⟨⟨⟨adv,ctx,site,outer,run,_,_⟩,moved⟩,nextQ⟩
    obtain ⟨m,_,plan⟩ := CopyGuard.faultLoadQueue adv.state atLoad moved.1 moved.2
      (.inl rfl) ctx site outer run nextQ
    refine ⟨m,plan.weaken ?_⟩
    rintro l' z ⟨⟨⟨park,ans⟩,loc⟩,lastQ⟩
    refine ⟨⟨park.scanStop,?_⟩,loc,lastQ⟩
    intro u wu away live
    have wa : Waiting (traceWith e sig b l) u := by
      rw [atLoad.actual]
      have held : Frame (HeldBytes u) c.cpu.external a.cpu.external :=
        adv.frame.mono fun _ hp =>
          ⟨hp.input,SlotModel.NetRun.Denial.held_outside u hp (by decide) (by decide)⟩
      exact waitingHeld held (keep u wu away)
    exact ans u wa fun s lo hi => live s (Nat.le_trans atLoad.order lo) hi

theorem TrapExit.checkedScanQueue
    (exit : TrapExit w e sig b k (traceWith e sig b k) (traceWith e sig b (k+1)) i v hv l d)
    (ent : PhysicalEntry ServiceVisits w e sig b k i)
    (pre : Span e sig (CheckedTick w e sig b) (k+1) (traceWith e sig b (k+1)) l d)
    (bound : k+1 + SlotModel.FaultDispatch.cost v hv ≤ l)
    (prior : ParkLocal (traceWith e sig b) l d)
    (files : TrapFiles w e sig k (traceWith e sig b (k+1)) l d)
    (cut : AtCut VisitInvariant w e sig b k l d) (q : QueueCut e sig b l d) :
    PhysicalPlan VisitInvariant w e sig b (fun t z =>
      Scanned w e sig b k t z ∧ ParkLocal (traceWith e sig b) t z ∧
      QueueCut e sig b t z) l d := by
  obtain ⟨n,pos,plan⟩ := exit.checkedDecisionQueue ent pre bound prior files cut q
  refine CopyGuard.parkContinue cut ⟨k,cut.order,ent.src.user.cpu.ready.slot.user.cpl⟩ ⟨n,pos,plan⟩ ?_
  rintro t a atDecision _ ⟨out,hist,held,nowQ⟩
  obtain ⟨m,_,next⟩ := out.checkedVisitQueue ent hist atDecision held nowQ
  refine ⟨m,next.history.weaken ?_⟩
  rintro j z ⟨span,_,⟨stop,ans⟩,moved,endQ⟩
  obtain ⟨_,act,_⟩ := span.traced atDecision.actual atDecision.covered
  refine ⟨⟨stop,?_⟩,moved,endQ⟩
  rintro u (call | ⟨wu,away⟩) live
  · have pc := call.1.2.2.2.1
    obtain ⟨vec,hv,_,_,rip,_⟩ := exit.proc.land.saved
    exact (idt_ne_lstar _ (rip.symm.trans pc)).elim
  rw [act]
  exact ans u wu away live

end Kernel.Proofs.Direct.RunGuardCold
