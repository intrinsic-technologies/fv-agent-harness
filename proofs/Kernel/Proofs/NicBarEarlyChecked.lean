import Kernel.Proofs.NicBarEarlyRule

namespace Kernel.Proofs.Direct.NetRun.Early
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

early_guard ColdGuard.Rng.boot_certificate
early_guard ColdGuard.Clock.entry
early_guard ColdGuard.Clock.exit
early_guard ColdGuard.Paging.run

end Kernel.Proofs.Direct.NetRun.Early
