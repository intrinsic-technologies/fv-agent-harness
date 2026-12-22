import Kernel.Proofs.ProcessRunExitChecked
import Kernel.Proofs.AssemblyDriverFramedNetwork
import Kernel.Proofs.AssemblyDriverFramedOrigin
import Kernel.Proofs.AssemblyDriverFramedPlan
import Kernel.Proofs.AssemblyDriverFramedPrefix
import Kernel.Proofs.AssemblyDriverFramedRule

variable [Kernel.Proofs.NetworkConfig]

slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ProcessExit.Checked Kernel.Proofs.Direct.SlotModel.ProcessExit.Framed Safe.tail_call
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ProcessExit.Checked Kernel.Proofs.Direct.SlotModel.ProcessExit.Framed Safe.routeExitGroup
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ProcessExit.Checked Kernel.Proofs.Direct.SlotModel.ProcessExit.Framed Safe.tail2084e6
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ProcessExit.Checked Kernel.Proofs.Direct.SlotModel.ProcessExit.Framed exit_route
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ProcessExit.Checked Kernel.Proofs.Direct.SlotModel.ProcessExit.Framed exit_enter_keeps
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ProcessExit.Checked Kernel.Proofs.Direct.SlotModel.ProcessExit.Framed exit_call_full
