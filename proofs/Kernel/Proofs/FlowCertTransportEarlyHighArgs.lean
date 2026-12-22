import Kernel.Proofs.FlowCertTransportEarlyHighArgRule

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.Early
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 700000

kept_arg copy_arg

kept_arg terminate

early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.UserMap.Cold.reset
early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.RoleLoader.Cold.commit_call
end Kernel.Proofs.Direct.NetRun.Early
