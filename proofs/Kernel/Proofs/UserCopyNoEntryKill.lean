import Kernel.Proofs.ProcessParentCopy
import Kernel.Proofs.UserCopyNoEntryExit
import Kernel.Proofs.ProcessRunKillQueueAll

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.CopyGuard
open Kernel.Proofs.Direct.Assembly.Slice
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

copy_row_replay [
  Kernel.Proofs.Direct.SlotModel.ProcessExit.bindPositive => Kernel.Proofs.Direct.CopyGuard.NoPlan.bindPositive,
  Kernel.Proofs.Direct.SlotModel.ProcessRun.releaseTrace => Kernel.Proofs.Direct.CopyGuard.releaseTrace,
  Kernel.Proofs.Direct.SlotModel.FaultDispatch.PrepCleanup.Physical.unmapPlan =>
    Kernel.Proofs.CopyExit.Kernel.Proofs.Direct.SlotModel.FaultDispatch.PrepCleanup.Physical.unmapPlan,
  Kernel.Proofs.Direct.SlotModel.FaultDispatch.PrepCleanup.Physical.selected =>
    Kernel.Proofs.CopyExit.Kernel.Proofs.Direct.SlotModel.FaultDispatch.PrepCleanup.Physical.selected,
  Kernel.Proofs.Direct.SlotModel.FaultDispatch.OrphanScan.Occupied.followTrapSafe => Kernel.Proofs.Direct.CopyGuard.Occupied.followTrapSafe
] in Kernel.Proofs.Direct.SlotModel.ProcessKill.killQueueAll

theorem killQueueAll : QueueRow (fun r _ _ _ => r = 26) AnswerStop :=
  @queueOf inferInstance (fun r _ _ _ => r = 26) AnswerStop
    (@Kernel.Proofs.CopyFree.Kernel.Proofs.Direct.SlotModel.ProcessKill.killQueueAll inferInstance)

end Kernel.Proofs.Direct.CopyGuard
