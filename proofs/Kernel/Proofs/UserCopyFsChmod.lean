import Kernel.Proofs.UserCopyFsStat
import Kernel.Proofs.UserCopyFsPaths
import Kernel.Proofs.VisitChmodFilter

variable [Kernel.Proofs.NetworkConfig]

set_option maxRecDepth 24000
set_option maxHeartbeats 12000000

fs_handler [
  Kernel.Proofs.Direct.SlotModel.FsRun.VisitChmod.ChmodCall.resolveS => Kernel.Proofs.Direct.SlotModel.FsRun.VisitChmod.ChmodCall.resolveU,
  Kernel.Proofs.Direct.SlotModel.FsRun.Paths.VisitChdir.chdirResolveS => Kernel.Proofs.Direct.SlotModel.FsRun.Paths.VisitChdir.chdirResolveU
] in
  Kernel.Proofs.Direct.SlotModel.FsRun.VisitChmod.chmodRowBodyF
  Kernel.Proofs.Direct.SlotModel.FsRun.Paths.VisitChdir.chdirBodyF
