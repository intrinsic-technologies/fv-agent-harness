import Kernel.Proofs.FamilyVmPhysRoute
import Kernel.Proofs.FamilyVmMmapReject
import Kernel.Proofs.VisitPidCall

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.Phys
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

namespace Checked
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm
  Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.Phys.Checked mmapRoute
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm
  Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.Phys.Checked mmapTail
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm
  Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.Phys.Checked mmapBad
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm
  Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.Phys.Checked MmapRoute.rejected
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.SysTransition.History
  Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.Phys.Checked Safe.check_runnable
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.SysTransition.History
  Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.Phys.Checked Safe.check_block
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.SysTransition.History
  Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.Phys.Checked Safe.result_store
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.SysTransition.History
  Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.Phys.Checked Safe.unwind
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.SysTransition.History
  Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.Phys.Checked Safe.Reply.nonblocking
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.SysTransition.History
  Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.Phys.Checked Safe.Rejected.answer
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm
  Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.Phys.Checked mmapRejectedAnswer
end Checked

namespace Framed
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.Phys.Checked
  Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.Phys.Framed mmapRoute
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.Phys.Checked
  Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.Phys.Framed mmapTail
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.Phys.Checked
  Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.Phys.Framed mmapBad
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.Phys.Checked
  Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.Phys.Framed MmapRoute.rejected
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.Phys.Checked
  Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.Phys.Framed Safe.check_runnable
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.Phys.Checked
  Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.Phys.Framed Safe.check_block
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.Phys.Checked
  Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.Phys.Framed Safe.result_store
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.Phys.Checked
  Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.Phys.Framed Safe.unwind
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.Phys.Checked
  Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.Phys.Framed Safe.Reply.nonblocking
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.Phys.Checked
  Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.Phys.Framed Safe.Rejected.answer
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.Phys.Checked
  Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.Phys.Framed mmapRejectedAnswer
end Framed

open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution

end Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.Phys
