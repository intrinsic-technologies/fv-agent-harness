import Kernel.Proofs.ProcessRunKillFramed
import Kernel.Proofs.FsSyscallCloseRoute

variable [Kernel.Proofs.NetworkConfig]

slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.SysTransition.History Kernel.Proofs.Direct.SlotModel.FsRecovery.SysClose.Checked Safe.routeClose
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.SysTransition.History Kernel.Proofs.Direct.SlotModel.FsRecovery.SysClose.Checked Safe.tail20845e
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.FsRecovery.SysClose Kernel.Proofs.Direct.SlotModel.FsRecovery.SysClose.Checked routedClose
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.FsRecovery.SysClose.Checked Kernel.Proofs.Direct.SlotModel.FsRecovery.SysClose.Framed Safe.routeClose
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.FsRecovery.SysClose.Checked Kernel.Proofs.Direct.SlotModel.FsRecovery.SysClose.Framed Safe.tail20845e
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.FsRecovery.SysClose.Checked Kernel.Proofs.Direct.SlotModel.FsRecovery.SysClose.Framed routedClose
