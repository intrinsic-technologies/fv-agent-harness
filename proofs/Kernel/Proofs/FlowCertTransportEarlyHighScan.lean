import Kernel.Proofs.FlowCertTransportEarlyHighProjection
import Kernel.Proofs.AssemblySliceCases
import Kernel.Proofs.DwordCompareWriteHandler
import Kernel.Proofs.NanoTimeEntryFrame
import Kernel.Proofs.NanoTimeRetired
import Kernel.Proofs.SysTransitionRetry
import Kernel.Proofs.UserFaultPath
import Kernel.Proofs.UserFaultSwitchAt

namespace Kernel.Proofs.Direct.NetRun.Early
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 750000

kept_stack call

kept_stack Scan.mark

kept_stack Scan.storeTotals

kept_stack Scan.finishMark

kept_stack Scan.fold

kept_stack Scan.write
end Kernel.Proofs.Direct.NetRun.Early
