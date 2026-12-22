import Kernel.Proofs.UserCopyReplay
import Kernel.Proofs.UserCopyOther
import Kernel.Proofs.SysCallAdminOpen

set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

copy_replay Kernel.Proofs.CopyAdmin [
  Kernel.Proofs.Registry.PC.Avoid.OtherSite => Kernel.Proofs.Direct.CopyGuard.OtherSite,
  Kernel.Proofs.Registry.PC.Avoid.markOther => Kernel.Proofs.Direct.CopyGuard.markOther,
  Kernel.Proofs.Registry.PC.Avoid.OtherCert => Kernel.Proofs.Direct.CopyGuard.OtherCert
] in Kernel.Proofs.Direct.SlotModel.NetRun.Admin.openA
