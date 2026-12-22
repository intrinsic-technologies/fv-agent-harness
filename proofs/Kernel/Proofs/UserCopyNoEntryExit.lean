import Kernel.Proofs.ProcessParentCopy
import Kernel.Proofs.UserCopyNoEntryArch
import Kernel.Proofs.UserCopyCleanupTrace
import Kernel.Proofs.UserCopyOccupied
import Kernel.Proofs.UserCopyNoEntryReap
import Kernel.Proofs.VisitExitQueueTail

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.CopyGuard
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World Kernel.Proofs.Checked.Execution
open Kernel.Proofs.Direct.Assembly.Slice
open NetRun.DenialVisit (AtCut VisitInvariant Transfer QueueCut)
open RunGuardCold (ParkLocal)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

copy_row_replay [] in Kernel.Proofs.Direct.SlotModel.ProcessExit.VisitExitGroup.exitQueue

theorem exitQueue : QueueRow (fun r _ _ _ => r = 25) ExitStop :=
  @queueOf inferInstance (fun r _ _ _ => r = 25) ExitStop
    (@Kernel.Proofs.CopyFree.Kernel.Proofs.Direct.SlotModel.ProcessExit.VisitExitGroup.exitQueue inferInstance)

copy_row_replay [
  Kernel.Proofs.Direct.SlotModel.ProcessExit.bindPositive => Kernel.Proofs.Direct.CopyGuard.NoPlan.bindPositive,
  Kernel.Proofs.Direct.SlotModel.ProcessRun.releaseTrace => Kernel.Proofs.Direct.CopyGuard.releaseTrace,
  Kernel.Proofs.Direct.SlotModel.FaultDispatch.PrepCleanup.Physical.orphanTrace => Kernel.Proofs.Direct.CopyGuard.orphanTrace,
  Kernel.Proofs.Direct.SlotModel.FaultDispatch.OrphanScan.Occupied.followKernelSafe => Kernel.Proofs.Direct.CopyGuard.Occupied.followKernelSafe
] in Kernel.Proofs.Direct.SlotModel.ProcessExit.VisitExitGroup.exitExitedQueue

theorem exitExitedQueue {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b y : PlatformState} {i : Fin 16} {k l : Nat}
    (cut : AtCut VisitInvariant w e sig b k l y) (stop : ExitStop w e sig b k i l y)
    (transfer : Transfer (traceWith e sig b) k l)
    (prior : ParkLocal (traceWith e sig b) l y) (queue : QueueCut e sig b l y) :
    PhysicalPlan VisitInvariant w e sig b (fun r f =>
      Span e sig (NetRun.DenialVisit.PhysicalTick VisitInvariant w e sig b) l y r f ∧
      ExitedStop w e sig b k i r f ∧ Transfer (traceWith e sig b) k r ∧
      ParkLocal (traceWith e sig b) r f ∧ QueueCut e sig b r f) l y := by
  obtain ⟨m,pos,plan⟩ :=
    Kernel.Proofs.CopyFree.Kernel.Proofs.Direct.SlotModel.ProcessExit.VisitExitGroup.exitExitedQueue
      cut stop transfer prior queue
  have actual := offTrace plan cut.actual cut.covered (fun t => t.2)
  exact ⟨m,pos,actual.map fun _ _ _ _ _ s => ⟨s.1.1,s.2⟩⟩

end Kernel.Proofs.Direct.CopyGuard
