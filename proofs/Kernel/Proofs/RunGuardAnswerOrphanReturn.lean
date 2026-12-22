import Kernel.Proofs.RegistryPCJournalRule
import Kernel.Proofs.SysTransitionInvalidPlan

namespace Kernel.Proofs.Registry.PC.Journal
set_option maxRecDepth 8192
set_option maxHeartbeats 360000
registry_journal SlotModel.ProcessRun.exit_restore
registry_journal SlotModel.SysTransition.BadStart.reschedule
end Kernel.Proofs.Registry.PC.Journal
