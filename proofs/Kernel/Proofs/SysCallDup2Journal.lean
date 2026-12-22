import Kernel.Proofs.SysCallDup2Early
import Kernel.Proofs.RegistryPCJournalRule

namespace Kernel.Proofs.Registry.PC.Journal
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
registry_journal SlotModel.FsRun.Dup2.prologue
end Kernel.Proofs.Registry.PC.Journal
