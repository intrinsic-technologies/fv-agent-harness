import Kernel.Proofs.UserCopyParkPhysical
import Kernel.Proofs.UserCopyScanReplay
import Kernel.Proofs.ScheduleRunIdleQueue
import Kernel.Proofs.ScheduleRunQueueIdleWait

variable [Kernel.Proofs.NetworkConfig]

set_option maxRecDepth 8192
set_option maxHeartbeats 2100000
copy_scan_replay Kernel.Proofs.CopyScan [] in
  Kernel.Proofs.Direct.RunGuardCold.emptyIdleQueue
  Kernel.Proofs.Direct.RunGuardCold.rejectedIdleQueue

namespace Kernel.Proofs.Direct.CopyGuard
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open RunGuardCold
open NetRun.DenialVisit (AtCut VisitInvariant QueueCut Scanned)
set_option autoImplicit false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x : PlatformState} {k : Nat}

theorem emptyIdleQueue (cut : AtCut VisitInvariant w e sig b k k (traceWith e sig b k))
    (prior : ParkLocal (traceWith e sig b) k (traceWith e sig b k))
    (h : EmptyPoll w e sig b k (traceWith e sig b k))
    (queue : QueueCut e sig b k (traceWith e sig b k)) :
    PhysicalPlan VisitInvariant w e sig b (fun l y =>
      EmptyPoll w e sig b l y ∧ ParkLocal (traceWith e sig b) l y ∧ QueueCut e sig b l y)
      k (traceWith e sig b k) := by
  obtain ⟨n,pos,path⟩ :=
    Kernel.Proofs.CopyScan.Kernel.Proofs.Direct.RunGuardCold.emptyIdleQueue cut prior h queue
  have checked := offTrace path cut.actual cut.covered (fun tick => tick.2)
  exact ⟨n,pos,checked.map fun _ _ _ _ _ tick => ⟨tick.1.1,tick.2⟩⟩

theorem rejectedIdleQueue (cut : AtCut VisitInvariant w e sig b k k (traceWith e sig b k))
    (prior : ParkLocal (traceWith e sig b) k (traceWith e sig b k))
    (h : RejectedPoll w e sig b k (traceWith e sig b k))
    (queue : QueueCut e sig b k (traceWith e sig b k)) :
    PhysicalPlan VisitInvariant w e sig b (fun l y =>
      RejectedPoll w e sig b l y ∧ ParkLocal (traceWith e sig b) l y ∧ QueueCut e sig b l y)
      k (traceWith e sig b k) := by
  obtain ⟨n,pos,path⟩ :=
    Kernel.Proofs.CopyScan.Kernel.Proofs.Direct.RunGuardCold.rejectedIdleQueue cut prior h queue
  have checked := offTrace path cut.actual cut.covered (fun tick => tick.2)
  exact ⟨n,pos,checked.map fun _ _ _ _ _ tick => ⟨tick.1.1,tick.2⟩⟩

theorem waitingIdleQueue (cut : AtCut VisitInvariant w e sig b k k x)
    (prior : ParkLocal (traceWith e sig b) k x) (wait : WaitingPoll w e sig b k x)
    (queue : QueueCut e sig b k x) :
    PhysicalPlan VisitInvariant w e sig b (fun l y =>
      Scanned w e sig b k l y ∧ ParkLocal (traceWith e sig b) l y ∧ QueueCut e sig b l y) k x := by
  obtain ⟨_,_,p⟩ := wait
  have facts := p.scan.parkFacts (fun i eq => (p.sleeper (p.active i eq)).2.2.1)
  obtain ⟨d,pos,path⟩ := Kernel.Proofs.CopyScan.Kernel.Proofs.Direct.RunGuardCold.WaitingState.passAnswerTrace p
  refine ⟨d,pos,(scanQueuePlan prior cut facts path queue).weaken ?_⟩
  rintro _ _ ⟨⟨scanned,moved⟩,kept⟩
  exact ⟨scanned,moved,kept⟩

end Kernel.Proofs.Direct.CopyGuard
