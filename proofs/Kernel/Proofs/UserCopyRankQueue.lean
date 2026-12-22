import Kernel.Proofs.UserCopyRankPhysical
import Kernel.Proofs.UserCopyRankReclaim
import Kernel.Proofs.UserCopyParkInstall

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.CopyGuard
open LoaderBoundary (AvoidCert)
open Registry.PC.ReturnJournal (Extra)
set_option autoImplicit false

omit [Kernel.Proofs.NetworkConfig] in
theorem rankFiltered {n : Nat} {a : View} {Q : View → Prop}
    (h : OtherCert Registry.PC.ReturnJournal.kept n a Q) :
    AvoidCert (RunGuardCold.ReturnLog.Bytes Extra) ScanMark n a Q :=
  otherSites h

end Kernel.Proofs.Direct.CopyGuard

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

copy_scan_replay Kernel.Proofs.CopyRank [
  Kernel.Proofs.Direct.RunGuardCold.ReturnLog.ofFiltered => Kernel.Proofs.Direct.CopyGuard.rankFiltered,
  Kernel.Proofs.Direct.RunGuardCold.ReturnLog.savedPlan => Kernel.Proofs.Direct.CopyGuard.savedPlan,
  Kernel.Proofs.Direct.RunGuardCold.ReturnLog.freshPlan => Kernel.Proofs.Direct.CopyGuard.freshPlan,
  Kernel.Proofs.Registry.PC.ReturnJournal.Checked.SlotModel.SysTransition.FastSelection.reload =>
    Kernel.Proofs.CopyChecked.Kernel.Proofs.Registry.PC.ReturnJournal.Checked.SlotModel.SysTransition.FastSelection.reload,
  Kernel.Proofs.Registry.PC.ReturnJournal.Checked.SlotModel.Schedule.fresh_return =>
    Kernel.Proofs.CopyChecked.Kernel.Proofs.Registry.PC.ReturnJournal.Checked.SlotModel.Schedule.fresh_return,
  Kernel.Proofs.Registry.PC.ReturnJournal.Checked.SlotModel.Schedule.restart_return =>
    Kernel.Proofs.CopyChecked.Kernel.Proofs.Registry.PC.ReturnJournal.Checked.SlotModel.Schedule.restart_return,
  Kernel.Proofs.Direct.RunGuardCold.ParkFacts.retryTrace =>
    Kernel.Proofs.CopyScan.Kernel.Proofs.Direct.RunGuardCold.ParkFacts.retryTrace,
  Kernel.Proofs.Direct.RunGuardCold.ParkFacts.installQueueTrace =>
    Kernel.Proofs.CopyScan.Kernel.Proofs.Direct.RunGuardCold.ParkFacts.installQueueTrace
] in
  Kernel.Proofs.Direct.RunGuardCold.AnswerRestore.rankedQueueKept
  Kernel.Proofs.Direct.RunGuardCold.ParkLanding.rankedQueueKept

namespace Kernel.Proofs.Direct.CopyGuard
open X86 X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World Kernel.Proofs.Checked.Execution
open RunGuardCold
open NetRun.DenialVisit (AtCut VisitInvariant ServiceCut QueueCut)
open Assembly.Slice (UserResources)
set_option autoImplicit false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x : PlatformState} {start k : Nat} {i : Fin 16} {ret : Addr}

theorem landingRankedQueue (p : ParkLanding w e sig b i ret k x)
    (cut : AtCut VisitInvariant w e sig b start k x)
    (svc : ServiceCut (traceWith e sig b) k) (ready : RankedVisitInputs x)
    (queue : QueueCut e sig b k x) :
    PhysicalPlan VisitInvariant w e sig b (fun l y =>
      ParkLocalNext w e sig b x k 16 l y ∧ QueueCut e sig b l y) k x :=
  rankedQueueResult (Kernel.Proofs.CopyRank.Kernel.Proofs.Direct.RunGuardCold.ParkLanding.rankedQueueKept
    p ready) cut svc ready p.seen p.common p.registered queue

end Kernel.Proofs.Direct.CopyGuard
