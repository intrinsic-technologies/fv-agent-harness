import Kernel.Proofs.UserFaultSurvivorLoad
import Kernel.Proofs.RunGuardPhysicalReload

namespace Kernel.Proofs.Registry.PC.PhysicalJournal
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

leaf_journal SlotModel.SysTransition.fault_bad
leaf_replay Kernel.Proofs.Registry.PC.Journal keeping Kernel.Proofs.Registry.PC.Journal.kept for badFault

end Kernel.Proofs.Registry.PC.PhysicalJournal
