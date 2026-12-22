import Kernel.Proofs.ProcessOutsideGetpid
import Kernel.Proofs.FamilyVmPhysMmapBad

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside.VmProof
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1800000

outside_driver_in Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.Phys.Framed
  Kernel.Proofs.Direct.ProcessOutside.VmProof Safe.routeBrk
outside_driver_in Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.Phys.Framed
  Kernel.Proofs.Direct.ProcessOutside.VmProof Safe.tail2082fa
outside_driver_in Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.Phys.Framed
  Kernel.Proofs.Direct.ProcessOutside.VmProof brkRouted
outside_driver_in Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.Phys.Framed
  Kernel.Proofs.Direct.ProcessOutside.VmProof Safe.routeMmap
outside_driver_in Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.Phys.Framed
  Kernel.Proofs.Direct.ProcessOutside.VmProof Safe.mmap_arguments
outside_driver_in Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.Phys.Framed
  Kernel.Proofs.Direct.ProcessOutside.VmProof Safe.tail208452
outside_driver_in Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.Phys.Framed
  Kernel.Proofs.Direct.ProcessOutside.VmProof mmapRouted
outside_driver_in Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.Phys.Framed
  Kernel.Proofs.Direct.ProcessOutside.VmProof Safe.routeMunmap
outside_driver_in Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.Phys.Framed
  Kernel.Proofs.Direct.ProcessOutside.VmProof Safe.tail2083c2
outside_driver_in Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.Phys.Framed
  Kernel.Proofs.Direct.ProcessOutside.VmProof munmapRouted
outside_driver_in Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.Phys.Framed
  Kernel.Proofs.Direct.ProcessOutside.VmProof mmapRoute
outside_driver_in Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.Phys.Framed
  Kernel.Proofs.Direct.ProcessOutside.VmProof mmapTail
outside_driver_in Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.Phys.Framed
  Kernel.Proofs.Direct.ProcessOutside.VmProof mmapBad
outside_driver_in Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.Phys.Framed
  Kernel.Proofs.Direct.ProcessOutside.VmProof MmapRoute.rejected
outside_driver_in Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.Phys.Framed
  Kernel.Proofs.Direct.ProcessOutside.VmProof Safe.check_runnable
outside_driver_in Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.Phys.Framed
  Kernel.Proofs.Direct.ProcessOutside.VmProof Safe.check_block
outside_driver_in Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.Phys.Framed
  Kernel.Proofs.Direct.ProcessOutside.VmProof Safe.result_store
outside_driver_in Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.Phys.Framed
  Kernel.Proofs.Direct.ProcessOutside.VmProof Safe.unwind
outside_driver_in Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.Phys.Framed
  Kernel.Proofs.Direct.ProcessOutside.VmProof Safe.Reply.nonblocking
outside_driver_in Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.Phys.Framed
  Kernel.Proofs.Direct.ProcessOutside.VmProof Safe.Rejected.answer
outside_driver_in Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.Phys.Framed
  Kernel.Proofs.Direct.ProcessOutside.VmProof mmapRejectedAnswer

end Kernel.Proofs.Direct.ProcessOutside.VmProof
