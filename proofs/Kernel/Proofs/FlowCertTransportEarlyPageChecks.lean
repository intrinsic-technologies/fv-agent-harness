import Kernel.Proofs.ConsoleRunLastXor
import Kernel.Proofs.ConsoleRunMacSelect
import Kernel.Proofs.NicBarEarlyChecked

namespace Kernel.Proofs.Direct.NetRun.Early
set_option maxRecDepth 16384
set_option maxHeartbeats 600000

early_guard Console.Payload.macEntry
early_guard Console.Payload.selectMac
early_guard Console.Masked.advance_mac
early_guard Borrow.stage_start
early_guard Console.Payload.clearEight
end Kernel.Proofs.Direct.NetRun.Early
