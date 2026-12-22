import Kernel.Proofs.ProcessOutsideNetTxFlag
import Kernel.Proofs.ProcessOutsideNetRxDown
import Kernel.Proofs.NicBarNetTxTeardownPlan

variable [Kernel.Proofs.NetworkConfig]

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000

copy_replay Kernel.Proofs.OutsideNet [
  Kernel.Proofs.Direct.NetRun.DenialVisit.Widen => Kernel.Proofs.Direct.ProcessOutside.Net.Wide,
  Kernel.Proofs.Registry.PC.TxStopJournal.above => Kernel.Proofs.Direct.ProcessOutside.Net.above,
  Kernel.Proofs.Registry.PC.PhysicalJournal.above => Kernel.Proofs.Direct.ProcessOutside.Net.above
] in Kernel.Proofs.Registry.PC.TxStopJournal.stopPushK
     Kernel.Proofs.Registry.PC.TxStopJournal.stopJeK
     Kernel.Proofs.Registry.PC.TxStopJournal.beginK
     Kernel.Proofs.Registry.PC.TxStopJournal.sqResultK
     Kernel.Proofs.Direct.SlotModel.NetRun.StopKept.Leaf.branchK
     Kernel.Proofs.Direct.SlotModel.NetRun.StopKept.Leaf.callSqK
     Kernel.Proofs.Direct.SlotModel.NetRun.StopKept.Leaf.callCqK
     Kernel.Proofs.Direct.SlotModel.NetRun.StopKept.Leaf.finishEioK

outside_cost Kernel.Proofs.OutsideNet [
  Kernel.Proofs.Registry.PC.Avoid.followOther => Kernel.Proofs.Direct.ProcessOutside.Net.followOther
] in Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.LiveCall.followFlight
     Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.LiveCall.followDevice
     Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Teardown.Pre.leaf
     Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Teardown.Post.leaf

outside_cost Kernel.Proofs.OutsideNet [] in
  Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Teardown.toSqRPlan
  Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Teardown.toSqR
  Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Teardown.finish
  Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Teardown.noCq
