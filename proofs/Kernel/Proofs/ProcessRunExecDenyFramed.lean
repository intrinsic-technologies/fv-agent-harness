import Kernel.Proofs.ProcessRunExecDenyChecked
import Kernel.Proofs.AssemblyDriverFramedNetwork
import Kernel.Proofs.AssemblyDriverFramedOrigin
import Kernel.Proofs.AssemblyDriverFramedPlan
import Kernel.Proofs.AssemblyDriverFramedPrefix
import Kernel.Proofs.AssemblyDriverFramedRule

variable [Kernel.Proofs.NetworkConfig]

slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ProcessRun.DenyChecked Kernel.Proofs.Direct.SlotModel.ProcessRun.DenyFramed Safe.tail_call
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ProcessRun.DenyChecked Kernel.Proofs.Direct.SlotModel.ProcessRun.DenyFramed Safe.check_runnable
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ProcessRun.DenyChecked Kernel.Proofs.Direct.SlotModel.ProcessRun.DenyFramed Safe.check_block
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ProcessRun.DenyChecked Kernel.Proofs.Direct.SlotModel.ProcessRun.DenyFramed Safe.unwind
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ProcessRun.DenyChecked Kernel.Proofs.Direct.SlotModel.ProcessRun.DenyFramed Safe.result_store
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ProcessRun.DenyChecked Kernel.Proofs.Direct.SlotModel.ProcessRun.DenyFramed Safe.routeExecve
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ProcessRun.DenyChecked Kernel.Proofs.Direct.SlotModel.ProcessRun.DenyFramed Safe.tail208464
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ProcessRun.DenyChecked Kernel.Proofs.Direct.SlotModel.ProcessRun.DenyFramed Safe.Reply.nonblocking
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ProcessRun.DenyChecked Kernel.Proofs.Direct.SlotModel.ProcessRun.DenyFramed exec_route
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ProcessRun.DenyChecked Kernel.Proofs.Direct.SlotModel.ProcessRun.DenyFramed exec_enter
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ProcessRun.DenyChecked Kernel.Proofs.Direct.SlotModel.ProcessRun.DenyFramed exec_compare
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ProcessRun.DenyChecked Kernel.Proofs.Direct.SlotModel.ProcessRun.DenyFramed exec_branch
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ProcessRun.DenyChecked Kernel.Proofs.Direct.SlotModel.ProcessRun.DenyFramed exec_refused
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ProcessRun.DenyChecked Kernel.Proofs.Direct.SlotModel.ProcessRun.DenyFramed ExecRoute.reject
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ProcessRun.DenyChecked Kernel.Proofs.Direct.SlotModel.ProcessRun.DenyFramed ExecRoute.schedule
