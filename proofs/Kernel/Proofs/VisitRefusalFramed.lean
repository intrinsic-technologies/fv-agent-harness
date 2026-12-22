import Kernel.Proofs.VisitRefusalChecked
import Kernel.Proofs.AssemblyDriverFramedNetwork
import Kernel.Proofs.AssemblyDriverFramedOrigin
import Kernel.Proofs.AssemblyDriverFramedPlan
import Kernel.Proofs.AssemblyDriverFramedPrefix
import Kernel.Proofs.AssemblyDriverFramedRule

variable [Kernel.Proofs.NetworkConfig]

slot_driver_framed Safe.routeReadApiToken
slot_driver_framed Safe.select_service

slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.VisitRefusal.Checked Kernel.Proofs.Direct.SlotModel.VisitRefusal.Framed Safe.Cert.retTo
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.VisitRefusal.Checked Kernel.Proofs.Direct.SlotModel.VisitRefusal.Framed Safe.epilogue
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.VisitRefusal.Checked Kernel.Proofs.Direct.SlotModel.VisitRefusal.Framed Safe.reject
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.VisitRefusal.Checked Kernel.Proofs.Direct.SlotModel.VisitRefusal.Framed Safe.raw_denied
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.VisitRefusal.Checked Kernel.Proofs.Direct.SlotModel.VisitRefusal.Framed Safe.raw_denied_at
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.VisitRefusal.Checked Kernel.Proofs.Direct.SlotModel.VisitRefusal.Framed Safe.unknown
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.VisitRefusal.Checked Kernel.Proofs.Direct.SlotModel.VisitRefusal.Framed Safe.Origin.fresh
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.VisitRefusal.Checked Kernel.Proofs.Direct.SlotModel.VisitRefusal.Framed Safe.Origin.denied
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.VisitRefusal.Checked Kernel.Proofs.Direct.SlotModel.VisitRefusal.Framed Safe.check_runnable
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.VisitRefusal.Checked Kernel.Proofs.Direct.SlotModel.VisitRefusal.Framed Safe.check_block
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.VisitRefusal.Checked Kernel.Proofs.Direct.SlotModel.VisitRefusal.Framed Safe.unwind
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.VisitRefusal.Checked Kernel.Proofs.Direct.SlotModel.VisitRefusal.Framed Safe.result_store
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.VisitRefusal.Checked Kernel.Proofs.Direct.SlotModel.VisitRefusal.Framed Safe.Reply.nonblocking
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.VisitRefusal.Checked Kernel.Proofs.Direct.SlotModel.VisitRefusal.Framed Safe.Rejected.answer
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.VisitRefusal.Checked Kernel.Proofs.Direct.SlotModel.VisitRefusal.Framed Safe.Origin.deny_answer
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.VisitRefusal.Checked Kernel.Proofs.Direct.SlotModel.VisitRefusal.Framed Safe.Origin.unknown_answer
