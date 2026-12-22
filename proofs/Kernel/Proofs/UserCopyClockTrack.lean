import Kernel.Proofs.UserCopyCallerReplay
import Kernel.Proofs.UserCopyCallerOut
import Kernel.Proofs.VisitClockCallBody

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

caller_track [
  Kernel.Proofs.Direct.SlotModel.StackCopyS.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.UserCopy.Bulk.copyOutEntry =>
    Kernel.Proofs.Direct.SlotModel.StackCopy.UserCopy.Bulk.callerOutS
] in Kernel.Proofs.Direct.SlotModel.NanoTime.Sys.ClockRow.copyTrackS

copyu_read SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.NanoTime.Sys.enter
copyu_read SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.NanoTime.Sys.afterStamp
copyu_read SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.NanoTime.Sys.invalid
