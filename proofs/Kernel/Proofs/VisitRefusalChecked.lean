import Kernel.Proofs.ProcessRunDriverReplay
import Kernel.Proofs.SysTransitionHistoryRefusal
import Kernel.Proofs.SlotModelHistoryGetpid
import Kernel.Proofs.NicBarNetDriverCheckedPrefix
import Kernel.Proofs.AssemblyDriverCheckedAvoid
import Kernel.Proofs.AssemblyDriverCheckedEntry
import Kernel.Proofs.AssemblyDriverCheckedOrigin
import Kernel.Proofs.AssemblyDriverCheckedPlan
import Kernel.Proofs.AssemblyDriverCheckedRule
import Kernel.Proofs.AssemblyDriverCheckedStub

variable [Kernel.Proofs.NetworkConfig]

slot_driver_checked Safe.routeReadApiToken
slot_driver_checked Safe.select_service

slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.SysTransition.History Kernel.Proofs.Direct.SlotModel.VisitRefusal.Checked Safe.Cert.retTo
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.SysTransition.History Kernel.Proofs.Direct.SlotModel.VisitRefusal.Checked Safe.epilogue
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.SysTransition.History Kernel.Proofs.Direct.SlotModel.VisitRefusal.Checked Safe.reject
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.SysTransition.History Kernel.Proofs.Direct.SlotModel.VisitRefusal.Checked Safe.raw_denied
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.SysTransition.History Kernel.Proofs.Direct.SlotModel.VisitRefusal.Checked Safe.raw_denied_at
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.SysTransition.History Kernel.Proofs.Direct.SlotModel.VisitRefusal.Checked Safe.unknown
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.SysTransition.History Kernel.Proofs.Direct.SlotModel.VisitRefusal.Checked Safe.Origin.fresh
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.SysTransition.History Kernel.Proofs.Direct.SlotModel.VisitRefusal.Checked Safe.Origin.denied
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.SysTransition.History Kernel.Proofs.Direct.SlotModel.VisitRefusal.Checked Safe.check_runnable
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.SysTransition.History Kernel.Proofs.Direct.SlotModel.VisitRefusal.Checked Safe.check_block
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.SysTransition.History Kernel.Proofs.Direct.SlotModel.VisitRefusal.Checked Safe.unwind
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.SysTransition.History Kernel.Proofs.Direct.SlotModel.VisitRefusal.Checked Safe.result_store
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.SysTransition.History Kernel.Proofs.Direct.SlotModel.VisitRefusal.Checked Safe.Reply.nonblocking
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.SysTransition.History Kernel.Proofs.Direct.SlotModel.VisitRefusal.Checked Safe.Rejected.answer
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.SysTransition.History Kernel.Proofs.Direct.SlotModel.VisitRefusal.Checked Safe.Origin.deny_answer
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.SysTransition.History Kernel.Proofs.Direct.SlotModel.VisitRefusal.Checked Safe.Origin.unknown_answer
