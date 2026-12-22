import Kernel.Proofs.ProcessSwitchTxFpAdmin

variable [Kernel.Proofs.NetworkConfig]

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

copy_replay Kernel.Proofs.TxFpReplay [
  Kernel.Proofs.Direct.NetRun.DenialVisit.PhysicalTick =>
    Kernel.Proofs.Direct.ProcessSwitch.TxFp.Tracked,
  Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.LiveCall.leaf =>
    Kernel.Proofs.Direct.ProcessSwitch.TxFp.txLeaf,
  Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Idle.stage =>
    Kernel.Proofs.Direct.ProcessSwitch.TxFp.txStage,
  Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Budget.advance =>
    Kernel.Proofs.Direct.ProcessSwitch.TxFp.txAdvance,
  Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Descriptor.Pending.next =>
    Kernel.Proofs.Direct.ProcessSwitch.TxFp.txDescriptor,
  Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Door.publish =>
    Kernel.Proofs.Direct.ProcessSwitch.TxFp.txDoor,
  Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Flying.plan =>
    Kernel.Proofs.Direct.ProcessSwitch.TxFp.txPollPlan,
  Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Returned.selected =>
    Kernel.Proofs.Direct.ProcessSwitch.TxFp.txSelected
] in
  Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Clean.reply
  Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Clean.handlerPlan

copy_replay Kernel.Proofs.TxFpReplay [
  Kernel.Proofs.Direct.NetRun.DenialVisit.PhysicalTick =>
    Kernel.Proofs.Direct.ProcessSwitch.TxFp.Tracked,
  Kernel.Proofs.Direct.NetRun.DenialVisit.VisitBacking.through =>
    Kernel.Proofs.Direct.ProcessSwitch.TxFp.txBacking,
  Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.LiveCall.leaf =>
    Kernel.Proofs.Direct.ProcessSwitch.TxFp.txLeaf,
  Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Teardown.LiveCall.flightFlag =>
    Kernel.Proofs.Direct.ProcessSwitch.TxFp.txFlag,
  Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Teardown.LiveCall.adminTick =>
    Kernel.Proofs.Direct.ProcessSwitch.TxFp.txAdmin
] in
  Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Teardown.plan
