import Kernel.Proofs.ProcessRunForkDispatch
import Kernel.Proofs.FamilyForkRefusal
import Kernel.Proofs.ProcessRunDriverReplay
import Kernel.Proofs.AssemblyDriverCheckedAvoid
import Kernel.Proofs.AssemblyDriverCheckedEntry
import Kernel.Proofs.AssemblyDriverCheckedOrigin
import Kernel.Proofs.AssemblyDriverCheckedPlan
import Kernel.Proofs.AssemblyDriverCheckedRule
import Kernel.Proofs.AssemblyDriverCheckedStub
import Kernel.Proofs.AssemblyDriverFramedNetwork
import Kernel.Proofs.AssemblyDriverFramedOrigin
import Kernel.Proofs.AssemblyDriverFramedPlan
import Kernel.Proofs.AssemblyDriverFramedPrefix
import Kernel.Proofs.AssemblyDriverFramedRule

variable [Kernel.Proofs.NetworkConfig]

set_option maxRecDepth 40000
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.SysTransition.History Kernel.Proofs.Direct.SlotModel.ProcessRun.ForkChecked Safe.routeFork
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.SysTransition.History Kernel.Proofs.Direct.SlotModel.ProcessRun.ForkChecked Safe.tail20836e
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.ProcessRun Kernel.Proofs.Direct.SlotModel.ProcessRun.ForkChecked fork_route

slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.SysTransition.History Kernel.Proofs.Direct.SlotModel.ProcessRun.ForkChecked Safe.check_runnable
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.SysTransition.History Kernel.Proofs.Direct.SlotModel.ProcessRun.ForkChecked Safe.check_block
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.SysTransition.History Kernel.Proofs.Direct.SlotModel.ProcessRun.ForkChecked Safe.unwind
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.SysTransition.History Kernel.Proofs.Direct.SlotModel.ProcessRun.ForkChecked Safe.result_store
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.SysTransition.History Kernel.Proofs.Direct.SlotModel.ProcessRun.ForkChecked Safe.Reply.nonblocking
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.SysTransition.History Kernel.Proofs.Direct.SlotModel.ProcessRun.ForkChecked Safe.Rejected.answer
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.ProcessRun Kernel.Proofs.Direct.SlotModel.ProcessRun.ForkChecked forkCompareSafe
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.ProcessRun Kernel.Proofs.Direct.SlotModel.ProcessRun.ForkChecked forkDenySafe
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.ProcessRun Kernel.Proofs.Direct.SlotModel.ProcessRun.ForkChecked forkPidSafe
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.ProcessRun Kernel.Proofs.Direct.SlotModel.ProcessRun.ForkChecked forkStartSafe
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.ProcessRun Kernel.Proofs.Direct.SlotModel.ProcessRun.ForkChecked forkFullSafe
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.ProcessRun Kernel.Proofs.Direct.SlotModel.ProcessRun.ForkChecked forkDeniedAnswer
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.ProcessRun Kernel.Proofs.Direct.SlotModel.ProcessRun.ForkChecked forkFullAnswer

slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ProcessRun.ForkChecked Kernel.Proofs.Direct.SlotModel.ProcessRun.ForkFramed Safe.routeFork
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ProcessRun.ForkChecked Kernel.Proofs.Direct.SlotModel.ProcessRun.ForkFramed Safe.tail20836e
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ProcessRun.ForkChecked Kernel.Proofs.Direct.SlotModel.ProcessRun.ForkFramed fork_route

slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ProcessRun.ForkChecked Kernel.Proofs.Direct.SlotModel.ProcessRun.ForkFramed Safe.check_runnable
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ProcessRun.ForkChecked Kernel.Proofs.Direct.SlotModel.ProcessRun.ForkFramed Safe.check_block
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ProcessRun.ForkChecked Kernel.Proofs.Direct.SlotModel.ProcessRun.ForkFramed Safe.unwind
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ProcessRun.ForkChecked Kernel.Proofs.Direct.SlotModel.ProcessRun.ForkFramed Safe.result_store
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ProcessRun.ForkChecked Kernel.Proofs.Direct.SlotModel.ProcessRun.ForkFramed Safe.Reply.nonblocking
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ProcessRun.ForkChecked Kernel.Proofs.Direct.SlotModel.ProcessRun.ForkFramed Safe.Rejected.answer
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ProcessRun.ForkChecked Kernel.Proofs.Direct.SlotModel.ProcessRun.ForkFramed forkCompareSafe
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ProcessRun.ForkChecked Kernel.Proofs.Direct.SlotModel.ProcessRun.ForkFramed forkDenySafe
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ProcessRun.ForkChecked Kernel.Proofs.Direct.SlotModel.ProcessRun.ForkFramed forkPidSafe
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ProcessRun.ForkChecked Kernel.Proofs.Direct.SlotModel.ProcessRun.ForkFramed forkStartSafe
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ProcessRun.ForkChecked Kernel.Proofs.Direct.SlotModel.ProcessRun.ForkFramed forkFullSafe
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ProcessRun.ForkChecked Kernel.Proofs.Direct.SlotModel.ProcessRun.ForkFramed forkDeniedAnswer
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ProcessRun.ForkChecked Kernel.Proofs.Direct.SlotModel.ProcessRun.ForkFramed forkFullAnswer
