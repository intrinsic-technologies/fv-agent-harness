import Kernel.Proofs.AssemblyLeafMap
import Kernel.Proofs.FamilyVmMapLoggedPage

namespace Kernel.Proofs.Registry.PC.MapJournal
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

leaf_journal_at Kernel.Proofs.Registry.PC.MapJournal Kernel.Proofs.Registry.PC.Journal.smallCallZero
leaf_journal_at Kernel.Proofs.Registry.PC.MapJournal Kernel.Proofs.Registry.PC.Journal.entryZero
leaf_journal_at Kernel.Proofs.Registry.PC.MapJournal Kernel.Proofs.Direct.SlotModel.HighCert.startZero

end Kernel.Proofs.Registry.PC.MapJournal
