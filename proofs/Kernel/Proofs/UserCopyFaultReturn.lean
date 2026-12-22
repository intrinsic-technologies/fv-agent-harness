import Kernel.Proofs.UserCopyFaultJournal
import Kernel.Proofs.UserCopyPlainReplay
import Kernel.Proofs.UserCopyReturnLog
import Kernel.Proofs.UserFaultLeafReturnPlans

variable [Kernel.Proofs.NetworkConfig]

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1700000

copy_other_replay Kernel.Proofs.CopyChecked [] in
  Kernel.Proofs.Direct.SlotModel.FaultDispatch.FaultLoaded.reloadReturn

copy_plain_replay Kernel.Proofs.CopyFault [
  Kernel.Proofs.Direct.RunGuardCold.ScanLog.otherSites => Kernel.Proofs.Direct.CopyGuard.otherSites,
  Kernel.Proofs.Direct.RunGuardCold.ParkInstallCert => Kernel.Proofs.Direct.CopyGuard.ParkInstallCert,
  Kernel.Proofs.Direct.RunGuardCold.ScanLog.Mark => Kernel.Proofs.Direct.CopyGuard.ScanMark,
  Kernel.Proofs.Direct.RunGuardCold.followRichPhys => Kernel.Proofs.Direct.CopyGuard.followRichPhys
] in
  Kernel.Proofs.Direct.SlotModel.FaultDispatch.FaultLoaded.richBadReturnPhys
