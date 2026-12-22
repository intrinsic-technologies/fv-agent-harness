import Kernel.Proofs.FlowCertTransportEarlyHighArgs

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.Early
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 650000

kept_high Kernel.Proofs.Direct.ProcRecovery.Cold.High.Source.bootPublic
kept_high Kernel.Proofs.Direct.ProcRecovery.Cold.High.Table.bootPublic
kept_high Kernel.Proofs.Direct.ProcRecovery.Cold.High.Header.bootPublic
kept_high Kernel.Proofs.Direct.ProcRecovery.Cold.High.Validate.stagePublic
kept_high Kernel.Proofs.Direct.ProcRecovery.Cold.High.Validate.bootCovered

early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.enter_load

kept_high Kernel.Proofs.Direct.NetRun.Loader.validateEntry
end Kernel.Proofs.Direct.NetRun.Early
