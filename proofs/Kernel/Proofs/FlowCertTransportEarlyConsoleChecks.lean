import Kernel.Proofs.FlowCertTransportEarlyTimed

namespace Kernel.Proofs.Direct.NetRun.Early
set_option maxRecDepth 16384
set_option maxHeartbeats 550000

early_guard EntryRestore.Handoff.prepare
early_guard Borrow.page_base
end Kernel.Proofs.Direct.NetRun.Early
