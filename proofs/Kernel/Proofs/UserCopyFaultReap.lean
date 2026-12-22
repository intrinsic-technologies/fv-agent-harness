import Kernel.Proofs.ProcessParentCopy
import Kernel.Proofs.UserCopyOccupied
import Kernel.Proofs.UserCopyCleanupTrace
import Kernel.Proofs.UserCopyScanReplay
import Kernel.Proofs.UserCopyPlainReplay
import Kernel.Proofs.RunGuardPhysicalFaultQueueReap

namespace Kernel.Proofs.Direct.CopyGuard
open Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Execution
set_option autoImplicit false

theorem bindIndexed {e : PlatformEnv} {sig : SignalSchedule} {P : Check}
    {R : Resume.Post} {S : Nat → Resume.Post} {i n : Nat} {x : PlatformState}
    (p : NoPlan e sig P n i x R)
    (next : ∀ {j y}, R j y → ∃ m, NoPlan e sig P m j y (S m)) :
    ∃ m, NoPlan e sig P (n+m) i x (S m) :=
  RunGuardCold.Cost.bindIndexed p next

end Kernel.Proofs.Direct.CopyGuard

set_option maxRecDepth 8192
set_option maxHeartbeats 3600000

copy_plain_replay Kernel.Proofs.CopyReap [
  Kernel.Proofs.Direct.RunGuardCold.Cost.bindIndexed => Kernel.Proofs.Direct.CopyGuard.bindIndexed,
  Kernel.Proofs.Direct.SlotModel.ProcessRun.releaseTrace => Kernel.Proofs.Direct.CopyGuard.releaseTrace,
  Kernel.Proofs.Direct.SlotModel.FaultDispatch.PrepCleanup.Physical.orphanTrace => Kernel.Proofs.Direct.CopyGuard.orphanTrace,
  Kernel.Proofs.Direct.SlotModel.FaultDispatch.OrphanScan.Occupied.followTrapSafe =>
    Kernel.Proofs.Direct.CopyGuard.Occupied.followTrapSafe,
  Kernel.Proofs.Direct.RunGuardCold.ScanLog.Mark => Kernel.Proofs.Direct.CopyGuard.ScanMark,
  Kernel.Proofs.Direct.RunGuardCold.ScanLog.Cert => Kernel.Proofs.Direct.CopyGuard.ScanCert,
  Kernel.Proofs.Direct.RunGuardCold.ScanLog.stamp => Kernel.Proofs.Direct.CopyGuard.scanStamp,
  Kernel.Proofs.Direct.RunGuardCold.ScanLog.otherSites => Kernel.Proofs.Direct.CopyGuard.otherSites,
  Kernel.Proofs.Direct.RunGuardCold.ScanLog.followTrap => Kernel.Proofs.Direct.CopyGuard.followTrap,
  Kernel.Proofs.Direct.RunGuardCold.ScanLog.Checked.SlotModel.Schedule.owner_empty =>
    Kernel.Proofs.CopyScan.Kernel.Proofs.Direct.RunGuardCold.ScanLog.Checked.SlotModel.Schedule.owner_empty,
  Kernel.Proofs.Direct.RunGuardCold.ScanLog.Checked.SlotModel.Schedule.scan_pop =>
    Kernel.Proofs.CopyScan.Kernel.Proofs.Direct.RunGuardCold.ScanLog.Checked.SlotModel.Schedule.scan_pop,
  Kernel.Proofs.Direct.RunGuardCold.ScanLog.Checked.SlotModel.Schedule.try_round =>
    Kernel.Proofs.CopyScan.Kernel.Proofs.Direct.RunGuardCold.ScanLog.Checked.SlotModel.Schedule.try_round,
  Kernel.Proofs.Direct.RunGuardCold.ParkFacts.retryTrace =>
    Kernel.Proofs.CopyScan.Kernel.Proofs.Direct.RunGuardCold.ParkFacts.retryTrace,
  Kernel.Proofs.Direct.RunGuardCold.ParkFacts.pollTrace =>
    Kernel.Proofs.CopyScan.Kernel.Proofs.Direct.RunGuardCold.ParkFacts.pollTrace,
  Kernel.Proofs.Direct.RunGuardCold.WaitingScan.toFaultLoadTrace => Kernel.Proofs.Direct.CopyGuard.toFaultLoadTrace
] in
  Kernel.Proofs.Direct.RunGuardCold.trapRoundTrace
  Kernel.Proofs.Direct.RunGuardCold.trapPopTrace
  Kernel.Proofs.Direct.RunGuardCold.TrapFailure.nextWaitingQueue
  Kernel.Proofs.Direct.RunGuardCold.TrapExit.decisionOccupiedLocal
