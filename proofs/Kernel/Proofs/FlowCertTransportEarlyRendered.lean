import Kernel.Proofs.FlowCertTransportEarlyHexWriter
import Kernel.Proofs.FlowCertTransportEarlySerialWait

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.Early
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1200000

early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.Console.Hex.localIp
early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.Console.Hex.peerIp
early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.Console.Hex.peerPort
early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.Console.Hex.commands
early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.Console.Report.render

early_console Report.run
end Kernel.Proofs.Direct.NetRun.Early
