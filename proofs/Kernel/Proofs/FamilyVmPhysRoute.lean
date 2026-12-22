import Kernel.Proofs.FamilyVmJEntry
import Kernel.Proofs.FamilyVmMmapEntry
import Kernel.Proofs.VisitGetcwdReplay

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.Phys
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

namespace Checked
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.SysTransition.History
  Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.Phys.Checked Safe.routeBrk
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.SysTransition.History
  Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.Phys.Checked Safe.tail2082fa
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm
  Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.Phys.Checked brkRouted
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.SysTransition.History
  Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.Phys.Checked Safe.routeMmap
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.SysTransition.History
  Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.Phys.Checked Safe.mmap_arguments
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.SysTransition.History
  Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.Phys.Checked Safe.tail208452
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm
  Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.Phys.Checked mmapRouted
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.SysTransition.History
  Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.Phys.Checked Safe.routeMunmap
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.SysTransition.History
  Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.Phys.Checked Safe.tail2083c2
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm
  Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.Phys.Checked munmapRouted
end Checked

namespace Framed
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.Phys.Checked
  Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.Phys.Framed Safe.routeBrk
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.Phys.Checked
  Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.Phys.Framed Safe.tail2082fa
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.Phys.Checked
  Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.Phys.Framed brkRouted
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.Phys.Checked
  Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.Phys.Framed Safe.routeMmap
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.Phys.Checked
  Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.Phys.Framed Safe.mmap_arguments
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.Phys.Checked
  Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.Phys.Framed Safe.tail208452
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.Phys.Checked
  Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.Phys.Framed mmapRouted
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.Phys.Checked
  Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.Phys.Framed Safe.routeMunmap
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.Phys.Checked
  Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.Phys.Framed Safe.tail2083c2
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.Phys.Checked
  Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.Phys.Framed munmapRouted
end Framed

end Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.Phys
