import Kernel.Proofs.HighCopyIngressNetRxJournal
import Kernel.Proofs.NetRunRxMask
import Kernel.Proofs.AssemblyLeafRule

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

namespace Kernel.Proofs.Registry.PC.PhysicalJournal

leaf_replay Kernel.Proofs.Registry.PC.Journal keeping Kernel.Proofs.Registry.PC.Journal.kept for
  rxPushAbove
leaf_journal SlotModel.DwordCompare.rxBegin
leaf_journal SlotModel.NetRun.Rx.toPoll
leaf_journal SlotModel.NetRun.Rx.branch
leaf_journal SlotModel.NetRun.Rx.toFields
leaf_journal SlotModel.DwordCompare.rxExit

registry_journal SlotModel.NetRun.Rx.mask
registry_journal SlotModel.NetRun.Rx.discard
leaf_journal SlotModel.NetRun.Rx.mask
leaf_journal SlotModel.NetRun.Rx.discard

end Kernel.Proofs.Registry.PC.PhysicalJournal
