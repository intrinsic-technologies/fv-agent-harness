import Kernel.Proofs.ProcessParentCopy
import Kernel.Proofs.UserCopyRankScan
import Kernel.Proofs.RunGuardPhysicalReclaimEndpoint
import Kernel.Proofs.UserCopyOccupied
import Kernel.Proofs.UserCopyReleaseTrace
import Kernel.Proofs.UserCopyCleanupTrace
import Kernel.Proofs.UserCopyReturnLog

namespace Kernel.Proofs.Direct.CopyGuard
open LoaderBoundary (AvoidCert)
open NetRun.DenialVisit (PassiveBytes)
set_option autoImplicit false

theorem rankJournal {n : Nat} {a : View} {Q : View → Prop}
    (h : PhysicalJournal.Cert n a Q) :
    AvoidCert (RunGuardCold.ReturnLog.Bytes PassiveBytes) ScanMark n a Q :=
  otherSites h

end Kernel.Proofs.Direct.CopyGuard

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

copy_scan_replay Kernel.Proofs.CopyRank [
  Kernel.Proofs.Direct.RunGuardCold.Cost.bindIndexed => Kernel.Proofs.Direct.CopyGuard.NoPlan.bindIndexed,
  Kernel.Proofs.Direct.RunGuardCold.ReturnLog.ofOther => Kernel.Proofs.Direct.CopyGuard.rankJournal,
  Kernel.Proofs.Direct.RunGuardCold.ReturnLog.follow => Kernel.Proofs.Direct.CopyGuard.followReturn,
  Kernel.Proofs.Direct.RunGuardCold.ScanLog.otherSites => Kernel.Proofs.Direct.CopyGuard.otherSites,
  Kernel.Proofs.Direct.SlotModel.ProcessRun.releaseTrace => Kernel.Proofs.Direct.CopyGuard.releaseTrace,
  Kernel.Proofs.Direct.SlotModel.FaultDispatch.PrepCleanup.Physical.orphanTrace =>
    Kernel.Proofs.Direct.CopyGuard.orphanTrace,
  Kernel.Proofs.Direct.SlotModel.FaultDispatch.OrphanScan.Occupied.followKernelSafe =>
    Kernel.Proofs.Direct.CopyGuard.Occupied.followKernelSafe
] in
  Kernel.Proofs.Direct.RunGuardCold.AnswerRestore.reclaimOccupied
  Kernel.Proofs.Direct.RunGuardCold.AnswerRestore.reclaimEndpoint
