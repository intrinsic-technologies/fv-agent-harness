import Kernel.Proofs.ScheduleRunQueueReloadFrame
import Kernel.Proofs.AssemblyRetryLocal

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open NetRun.DenialVisit (VisitInvariant AtCut PhysicalPlan Scanned QueueCut)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 490000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x : PlatformState} {k : Nat}

theorem waitingIdleQueue (cut : AtCut VisitInvariant w e sig b k k x)
    (prior : ParkLocal (traceWith e sig b) k x) (wait : WaitingPoll w e sig b k x)
    (queue : QueueCut e sig b k x) :
    PhysicalPlan VisitInvariant w e sig b (fun l y =>
      Scanned w e sig b k l y ∧ ParkLocal (traceWith e sig b) l y ∧ QueueCut e sig b l y) k x := by
  obtain ⟨_,_,p⟩ := wait
  have facts := p.scan.parkFacts (fun i eq => (p.sleeper (p.active i eq)).2.2.1)
  obtain ⟨d,pos,path⟩ := p.passAnswerTrace
  refine ⟨d,pos,(prior.scanQueuePlan cut facts path queue).weaken ?_⟩
  rintro _ _ ⟨⟨scanned,moved⟩,kept⟩
  exact ⟨scanned,moved,kept⟩

end Kernel.Proofs.Direct.RunGuardCold
