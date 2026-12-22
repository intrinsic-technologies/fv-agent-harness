import Kernel.Proofs.UserCopyOtherReplay
import Kernel.Proofs.FamilyExecSlotImage
import Kernel.Proofs.FamilyExecSlotSweepPlan

variable [Kernel.Proofs.NetworkConfig]

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

copy_other_replay Kernel.Proofs.CopyExecSweep [] in
  Kernel.Proofs.Direct.SlotModel.FsRecovery.Close.enterExecSplitW
  Kernel.Proofs.Direct.SlotModel.FsRecovery.Close.Reap.Live.sweepExec
  Kernel.Proofs.Direct.SlotModel.FsRecovery.Close.closeExecSplitW
  Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.imageSetupLeaf
  Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.imageTailLeaf
