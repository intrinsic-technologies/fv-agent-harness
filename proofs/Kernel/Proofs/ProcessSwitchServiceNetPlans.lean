import Kernel.Proofs.ProcessSwitchServiceNetAdmin

variable [Kernel.Proofs.NetworkConfig]

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

copy_replay Kernel.Proofs.ServiceNetReplay [
  Kernel.Proofs.Direct.NetRun.DenialVisit.PhysicalTick =>
    Kernel.Proofs.Direct.ProcessSwitch.ServiceNet.Tracked,
  Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.LiveCall.leaf =>
    Kernel.Proofs.Direct.ProcessSwitch.ServiceNet.txLeaf,
  Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Idle.stage =>
    Kernel.Proofs.Direct.ProcessSwitch.ServiceNet.txStage,
  Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Budget.advance =>
    Kernel.Proofs.Direct.ProcessSwitch.ServiceNet.txAdvance,
  Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Descriptor.Pending.next =>
    Kernel.Proofs.Direct.ProcessSwitch.ServiceNet.txDescriptor,
  Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Door.publish =>
    Kernel.Proofs.Direct.ProcessSwitch.ServiceNet.txDoor,
  Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Flying.next =>
    Kernel.Proofs.Direct.ProcessSwitch.ServiceNet.txPoll,
  Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Returned.selected =>
    Kernel.Proofs.Direct.ProcessSwitch.ServiceNet.txSelected
] in
  Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Clean.reply
  Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Clean.handlerPlan

copy_replay Kernel.Proofs.ServiceNetReplay [
  Kernel.Proofs.Direct.NetRun.DenialVisit.PhysicalTick =>
    Kernel.Proofs.Direct.ProcessSwitch.ServiceNet.Tracked,
  Kernel.Proofs.Direct.NetRun.DenialVisit.VisitBacking.through =>
    Kernel.Proofs.Direct.ProcessSwitch.ServiceNet.txBacking,
  Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.LiveCall.leaf =>
    Kernel.Proofs.Direct.ProcessSwitch.ServiceNet.txLeaf,
  Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Teardown.LiveCall.flightFlag =>
    Kernel.Proofs.Direct.ProcessSwitch.ServiceNet.txFlag,
  Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Teardown.LiveCall.adminTick =>
    Kernel.Proofs.Direct.ProcessSwitch.ServiceNet.txAdmin
] in
  Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Teardown.plan
