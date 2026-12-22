import Kernel.Proofs.ProcessSwitchImageNetAdmin

variable [Kernel.Proofs.NetworkConfig]

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

copy_replay Kernel.Proofs.ImageNetReplay [
  Kernel.Proofs.Direct.NetRun.DenialVisit.PhysicalTick =>
    Kernel.Proofs.Direct.ProcessSwitch.ImageNet.Tracked,
  Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.LiveCall.leaf =>
    Kernel.Proofs.Direct.ProcessSwitch.ImageNet.txLeaf,
  Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Idle.stage =>
    Kernel.Proofs.Direct.ProcessSwitch.ImageNet.txStage,
  Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Budget.advance =>
    Kernel.Proofs.Direct.ProcessSwitch.ImageNet.txAdvance,
  Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Descriptor.Pending.next =>
    Kernel.Proofs.Direct.ProcessSwitch.ImageNet.txDescriptor,
  Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Door.publish =>
    Kernel.Proofs.Direct.ProcessSwitch.ImageNet.txDoor,
  Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Flying.next =>
    Kernel.Proofs.Direct.ProcessSwitch.ImageNet.txPoll,
  Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Returned.selected =>
    Kernel.Proofs.Direct.ProcessSwitch.ImageNet.txSelected
] in
  Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Clean.reply
  Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Clean.handlerPlan

copy_replay Kernel.Proofs.ImageNetReplay [
  Kernel.Proofs.Direct.NetRun.DenialVisit.PhysicalTick =>
    Kernel.Proofs.Direct.ProcessSwitch.ImageNet.Tracked,
  Kernel.Proofs.Direct.NetRun.DenialVisit.VisitBacking.through =>
    Kernel.Proofs.Direct.ProcessSwitch.ImageNet.txBacking,
  Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.LiveCall.leaf =>
    Kernel.Proofs.Direct.ProcessSwitch.ImageNet.txLeaf,
  Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Teardown.LiveCall.flightFlag =>
    Kernel.Proofs.Direct.ProcessSwitch.ImageNet.txFlag,
  Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Teardown.LiveCall.adminTick =>
    Kernel.Proofs.Direct.ProcessSwitch.ImageNet.txAdmin
] in
  Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Teardown.plan
