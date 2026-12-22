import Kernel.Proofs.FlowCertTransportEarlyHighScratch
import Kernel.Proofs.FlowCertTransportEarlyHighEntry

namespace Kernel.Proofs.Direct.NetRun.Early
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 600000

early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.UserCopy.Boot.Bulk.header
early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.UserCopy.Boot.Bulk.checkCall
early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.UserCopy.Boot.Leaf.check_leaves
early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.UserCopy.Boot.Bulk.checkResult
early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.UserCopy.Boot.Bulk.start
early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.UserCopy.Boot.Bulk.finish
early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.UserCopy.Boot.Bulk.prepare
early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.UserCopy.Boot.Bulk.advance
early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.UserCopy.Boot.Bulk.done
end Kernel.Proofs.Direct.NetRun.Early
