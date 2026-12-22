import Kernel.Proofs.NicBarNetPickRule

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.Pick
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 380000

nicbar_net_cert test_current
nicbar_net_cert zero_ax
nicbar_net_cert fs_args
nicbar_net_cert gs_args
nicbar_net_cert scan_candidate_plan
nicbar_net_cert select_save
nicbar_net_cert saved_call
nicbar_net_cert fresh_return

end Kernel.Proofs.Direct.NetRun.Pick
