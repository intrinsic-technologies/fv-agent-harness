import Kernel.Proofs.FlowCertTransportEarlyColdRecordRule
import Kernel.Proofs.NicBarEarlyRamfs

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.Early
set_option maxRecDepth 16384
set_option maxHeartbeats 600000

kept_process clear_record

kept_process put_runnable

kept_process put_id

kept_process put_permissions

kept_process put_root

kept_process prepare_fx

kept_process fx_copy
end Kernel.Proofs.Direct.NetRun.Early
