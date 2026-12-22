import Kernel.Proofs.ProcessRunDriverReplayWith
import Kernel.Proofs.ProcessRunKillChecked
import Kernel.Proofs.ProcessRunKillFramed
import Kernel.Proofs.ProcessRunKillVictimSaved
import Kernel.Proofs.ProcessRunKillVictimTail
import Kernel.Proofs.AssemblyDriverFramedNetwork
import Kernel.Proofs.AssemblyDriverFramedOrigin
import Kernel.Proofs.AssemblyDriverFramedPlan
import Kernel.Proofs.AssemblyDriverFramedPrefix
import Kernel.Proofs.AssemblyDriverFramedRule

variable [Kernel.Proofs.NetworkConfig]

slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.Kill Kernel.Proofs.Direct.SlotModel.ProcessKill.Checked routed
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.Kill Kernel.Proofs.Direct.SlotModel.ProcessKill.Checked replyProof
slot_driver_checked_from Kernel.Proofs.Direct.SlotModel.ProcessKill Kernel.Proofs.Direct.SlotModel.ProcessKill.Checked victim_handler with Kernel.Proofs.Direct.SlotModel.Kill
slot_driver_checked_from Kernel.Proofs.Direct.SlotModel.ProcessKill Kernel.Proofs.Direct.SlotModel.ProcessKill.Checked kill_victim_routed with Kernel.Proofs.Direct.SlotModel.Kill
slot_driver_checked_from Kernel.Proofs.Direct.SlotModel.ProcessKill Kernel.Proofs.Direct.SlotModel.ProcessKill.Checked victimReturn with Kernel.Proofs.Direct.SlotModel.Kill
slot_driver_checked_from Kernel.Proofs.Direct.SlotModel.ProcessKill Kernel.Proofs.Direct.SlotModel.ProcessKill.Checked victimPops with Kernel.Proofs.Direct.SlotModel.Kill
slot_driver_checked_from Kernel.Proofs.Direct.SlotModel.ProcessKill Kernel.Proofs.Direct.SlotModel.ProcessKill.Checked victimTail with Kernel.Proofs.Direct.SlotModel.Kill
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ProcessKill.Checked Kernel.Proofs.Direct.SlotModel.ProcessKill.Framed routed
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ProcessKill.Checked Kernel.Proofs.Direct.SlotModel.ProcessKill.Framed replyProof
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ProcessKill.Checked Kernel.Proofs.Direct.SlotModel.ProcessKill.Framed victim_handler
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ProcessKill.Checked Kernel.Proofs.Direct.SlotModel.ProcessKill.Framed kill_victim_routed
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ProcessKill.Checked Kernel.Proofs.Direct.SlotModel.ProcessKill.Framed victimReturn
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ProcessKill.Checked Kernel.Proofs.Direct.SlotModel.ProcessKill.Framed victimPops
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ProcessKill.Checked Kernel.Proofs.Direct.SlotModel.ProcessKill.Framed victimTail
