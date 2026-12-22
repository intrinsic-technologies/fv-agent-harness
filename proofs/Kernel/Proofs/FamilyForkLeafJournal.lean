import Kernel.Proofs.FamilyForkJournal
import Kernel.Proofs.FamilyForkPrep
import Kernel.Proofs.AssemblyLeafRule
import Kernel.Proofs.HighCopyIngressNetRxReply

namespace Kernel.Proofs.Registry.PC.PhysicalJournal
open Direct Direct.NetRun.DenialVisit
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Direct.LoaderBoundary (Avoids)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

leaf_journal SlotModel.ProcessRun.ForkEntry.search
leaf_journal SlotModel.ProcessRun.ForkEntry.exhausted
leaf_journal SlotModel.ProcessRun.ForkAtTarget.choose

end Kernel.Proofs.Registry.PC.PhysicalJournal
