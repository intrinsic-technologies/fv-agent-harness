import Kernel.Proofs.UserCopyInstallIssue
import Kernel.Proofs.UserCopyScanReplay
import Kernel.Proofs.ScheduleRunQueueReloadInstall

namespace Kernel.Proofs.Direct.CopyGuard
open Kernel.Spec.Platform Kernel.Proofs.Checked.Execution
set_option autoImplicit false

theorem installPrior {e : PlatformEnv} {sig : SignalSchedule} {k : Nat}
    {b : PlatformState} {P : Check} {n : Nat} {Z : Resume.Post}
    (plan : NoPlan e sig P n k b Z) (prior : UserRun.Prior sig k b) :
    NoPlan e sig P n k b (fun j a => Z j a ∧ UserRun.Prior sig j a) :=
  SlotModel.Schedule.carry_prior plan prior

end Kernel.Proofs.Direct.CopyGuard

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000
copy_scan_replay Kernel.Proofs.CopyScan [
  Kernel.Proofs.Direct.SlotModel.Schedule.carry_prior => Kernel.Proofs.Direct.CopyGuard.installPrior,
  Kernel.Proofs.Direct.RunGuardCold.parkRetMiss =>
    Kernel.Proofs.Direct.RunGuardCold.CopyInstall.parkRetMiss,
  Kernel.Proofs.Direct.RunGuardCold.parkInstallRet =>
    Kernel.Proofs.Direct.RunGuardCold.CopyInstall.parkInstallRet,
  Kernel.Proofs.Direct.RunGuardCold.parkWriteCurrent =>
    Kernel.Proofs.Direct.RunGuardCold.CopyInstall.parkWriteCurrent,
  Kernel.Proofs.Direct.RunGuardCold.parkSaveFp =>
    Kernel.Proofs.Direct.RunGuardCold.CopyInstall.parkSaveFp,
  Kernel.Proofs.Direct.RunGuardCold.parkRestoreFp =>
    Kernel.Proofs.Direct.RunGuardCold.CopyInstall.parkRestoreFp,
  Kernel.Proofs.Direct.RunGuardCold.parkSetRoot =>
    Kernel.Proofs.Direct.RunGuardCold.CopyInstall.parkSetRoot,
  Kernel.Proofs.Direct.RunGuardCold.parkSetBase =>
    Kernel.Proofs.Direct.RunGuardCold.CopyInstall.parkSetBase,
  Kernel.Proofs.Direct.RunGuardCold.parkSetNull =>
    Kernel.Proofs.Direct.RunGuardCold.CopyInstall.parkSetNull
] in
  Kernel.Proofs.Direct.RunGuardCold.ParkFacts.installQueueTrace
