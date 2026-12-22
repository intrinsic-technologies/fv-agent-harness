import Kernel.Proofs.UserCopyNoEntryRule
import Kernel.Proofs.VisitMkdirQueue
import Kernel.Proofs.FsSyscallOpenQueueDispatch
import Kernel.Proofs.NicAdminChdirReplay
import Kernel.Proofs.VisitChmodRoute
import Kernel.Proofs.FamilyFilesDentsReplay

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.CopyReplay
open Lean Elab Command
set_option maxRecDepth 24000
set_option maxHeartbeats 12000000

run_cmd liftCoreM (run ⟨`Kernel.Proofs.FsDenied, rowRules⟩ #[
  `Kernel.Proofs.Direct.Assembly.Slice.FamilyPaths.VisitMkdir.deniedPlan,
  `Kernel.Proofs.Direct.SlotModel.FsRun.VisitMkdir.Framed.deniedAnswer,
  `Kernel.Proofs.Direct.SlotModel.FsRun.OpenQueue.openDenied,
  `Kernel.Proofs.Direct.SlotModel.FsRun.VisitChmod.chmodDenied,
  `Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.dentsDenied,
  `Kernel.Proofs.Direct.SlotModel.ChdirReplay.chdirClosedF])

end Kernel.Proofs.CopyReplay
