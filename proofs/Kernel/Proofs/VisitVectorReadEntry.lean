import Kernel.Proofs.FamilyVectorIOFreshEntry
import Kernel.Proofs.ProcessRunDriverReplay
import Kernel.Proofs.AssemblyDriverFramedNetwork

variable [Kernel.Proofs.NetworkConfig]

slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.SysTransition.History
  Kernel.Proofs.Direct.RunGuardCold.Fresh.VectorVisit.Checked Safe.routeReadv
slot_driver_framed_in Kernel.Proofs.Direct.RunGuardCold.Fresh.VectorVisit.Checked
  Kernel.Proofs.Direct.RunGuardCold.Fresh.VectorVisit Safe.routeReadv

slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.SysTransition.History
  Kernel.Proofs.Direct.RunGuardCold.Fresh.VectorVisit.Checked Safe.tail2083b2
slot_driver_framed_in Kernel.Proofs.Direct.RunGuardCold.Fresh.VectorVisit.Checked
  Kernel.Proofs.Direct.RunGuardCold.Fresh.VectorVisit Safe.tail2083b2

slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.SysTransition.History
  Kernel.Proofs.Direct.RunGuardCold.Fresh.VectorVisit.Checked Safe.routeWritev
slot_driver_framed_in Kernel.Proofs.Direct.RunGuardCold.Fresh.VectorVisit.Checked
  Kernel.Proofs.Direct.RunGuardCold.Fresh.VectorVisit Safe.routeWritev

slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.SysTransition.History
  Kernel.Proofs.Direct.RunGuardCold.Fresh.VectorVisit.Checked Safe.tail208476
slot_driver_framed_in Kernel.Proofs.Direct.RunGuardCold.Fresh.VectorVisit.Checked
  Kernel.Proofs.Direct.RunGuardCold.Fresh.VectorVisit Safe.tail208476

slot_driver_checked_in Kernel.Proofs.Direct.RunGuardCold.Fresh
  Kernel.Proofs.Direct.RunGuardCold.Fresh.VectorVisit.Checked routedReadv
slot_driver_framed_in Kernel.Proofs.Direct.RunGuardCold.Fresh.VectorVisit.Checked
  Kernel.Proofs.Direct.RunGuardCold.Fresh.VectorVisit routedReadv

slot_driver_checked_in Kernel.Proofs.Direct.RunGuardCold.Fresh
  Kernel.Proofs.Direct.RunGuardCold.Fresh.VectorVisit.Checked routedWritev
slot_driver_framed_in Kernel.Proofs.Direct.RunGuardCold.Fresh.VectorVisit.Checked
  Kernel.Proofs.Direct.RunGuardCold.Fresh.VectorVisit routedWritev
