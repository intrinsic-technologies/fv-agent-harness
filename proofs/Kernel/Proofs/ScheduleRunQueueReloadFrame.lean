import Kernel.Proofs.ScheduleRunQueueReloadMemory
import Kernel.Proofs.AssemblyQueueCut

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open NetRun.DenialVisit (VisitInvariant AtCut PhysicalTick QueueCut)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 490000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y a z : PlatformState} {u dest : Option (Fin 16)} {ret nr : Addr}
  {start k j l m first n : Nat} {idle flag : Bool} {v : Fin 16} {V : Resume.Post}

theorem queueParkScan (queue : QueueCut e sig b k x) (hb : Booted pin w e b)
    (path : Span e sig (ParkScanTick w e sig dest) k x l y) :
    QueueCut e sig b l y := by
  have fr := queueScanFrame hb.1 path
  exact queue.quiet hb path (fun s => (parkScanChecks (b := b) hb.1 s.root).2.toQuietCpu)
    (Frame.mono fr fun _ hp => .inl hp) (Frame.mono fr fun _ hp => .inr hp)

theorem queueInstall (queue : QueueCut e sig b k x) (hb : Booted pin w e b)
    (path : Span e sig (ParkInstallTick e sig (Schedule.ChangeDetail w e sig v)) k x l y)
    (fr : ReloadFrame x y) : QueueCut e sig b l y :=
  queue.quiet hb (ParkInstallTick.log path)
    (fun s => (RunService.GuardedCpu.recordedChange hb.1 hb.2.1 s).toQuietCpu)
    (Frame.mono fr fun _ hp => .inl hp) (Frame.mono fr fun _ hp => .inr hp)

theorem ParkLocal.scanQueuePlan (prior : ParkLocal (traceWith e sig b) k x)
    (cut : AtCut VisitInvariant w e sig b start k x)
    (src : ParkFacts w e sig b u ret flag k x)
    (path : Resume.PlanCost e sig (ParkScanTick w e sig dest) m k x V)
    (queue : QueueCut e sig b k x) :
    Resume.PlanCost e sig (PhysicalTick VisitInvariant w e sig b) m k x
      (fun l y => (V l y ∧ ParkLocal (traceWith e sig b) l y) ∧ QueueCut e sig b l y) := by
  refine (prior.scanPlan cut src path.history).weaken ?_
  rintro _ _ ⟨⟨span,_,out⟩,moved⟩
  exact ⟨⟨out,moved⟩,queueParkScan queue cut.boot span⟩

end Kernel.Proofs.Direct.RunGuardCold
