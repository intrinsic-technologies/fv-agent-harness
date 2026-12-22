import Kernel.Proofs.UserCopyScanReplay
import Kernel.Proofs.RunGuardPhysicalDecision

namespace Kernel.Proofs.Direct.CopyGuard
open Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Execution
set_option autoImplicit false

theorem NoPlan.bindIndexed {e : PlatformEnv} {sig : SignalSchedule} {P : Check}
    {R : Resume.Post} {S : Nat → Resume.Post} {i n : Nat} {x : PlatformState}
    (p : NoPlan e sig P n i x R)
    (next : ∀ {j y}, R j y → ∃ m, NoPlan e sig P m j y (S m)) :
    ∃ m, NoPlan e sig P (n+m) i x (S m) :=
  RunGuardCold.Cost.bindIndexed p next

end Kernel.Proofs.Direct.CopyGuard

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

copy_scan_replay Kernel.Proofs.CopyRank [
  Kernel.Proofs.Direct.RunGuardCold.ScanLog.Checked.SlotModel.Schedule.try_round =>
    Kernel.Proofs.CopyScan.Kernel.Proofs.Direct.RunGuardCold.ScanLog.Checked.SlotModel.Schedule.try_round,
  Kernel.Proofs.Direct.RunGuardCold.ScanLog.Checked.SlotModel.Schedule.scan_none =>
    Kernel.Proofs.CopyScan.Kernel.Proofs.Direct.RunGuardCold.ScanLog.Checked.SlotModel.Schedule.scan_none,
  Kernel.Proofs.Direct.RunGuardCold.ScanLog.Checked.SlotModel.Schedule.scan_pop =>
    Kernel.Proofs.CopyScan.Kernel.Proofs.Direct.RunGuardCold.ScanLog.Checked.SlotModel.Schedule.scan_pop,
  Kernel.Proofs.Direct.RunGuardCold.Cost.bindIndexed => Kernel.Proofs.Direct.CopyGuard.NoPlan.bindIndexed
] in
  Kernel.Proofs.Direct.RunGuardCold.ScanLog.scanDecision
  Kernel.Proofs.Direct.RunGuardCold.ScanLog.enterPoll
