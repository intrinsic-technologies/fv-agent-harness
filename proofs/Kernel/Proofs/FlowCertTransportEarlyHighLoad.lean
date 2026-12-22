import Kernel.Proofs.FlowCertTransportEarlyHighFragment

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.Early
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 700000

kept_high Kernel.Proofs.Direct.ProcRecovery.Cold.High.Load.mapSegment
kept_high Kernel.Proofs.Direct.ProcRecovery.Cold.High.Load.copySegment
kept_high Kernel.Proofs.Direct.ProcRecovery.Cold.High.Load.one
kept_high Kernel.Proofs.Direct.ProcRecovery.Cold.High.Load.iterateRows
kept_high Kernel.Proofs.Direct.ProcRecovery.Cold.High.Load.bootPublic
kept_high Kernel.Proofs.Direct.ProcRecovery.Cold.High.Load.mapStackKept
kept_high Kernel.Proofs.Direct.ProcRecovery.Cold.Load.boot
kept_high Kernel.Proofs.Direct.NetRun.Loader.afterLoad
kept_high Kernel.Proofs.Direct.NetRun.Loader.stackMap
end Kernel.Proofs.Direct.NetRun.Early
