import Kernel.Proofs.PrepCleanupReleaseCerts
import Kernel.Proofs.FsSyscallInodeLeaves

namespace Kernel.Proofs.Registry.PC.Journal
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

registry_journal SlotModel.ProcessRun.exit_directory

end Kernel.Proofs.Registry.PC.Journal
