import Kernel.Proofs.RunGuardPhysicalReleaseSweep
import Kernel.Proofs.FsSyscallSysClose

namespace Kernel.Proofs.Registry.PC.ReapJournal
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

leaf_journal_in Kernel.Proofs.Registry.PC.ReapJournal SlotModel.FsRecovery.SysClose.lookup
leaf_journal_in Kernel.Proofs.Registry.PC.ReapJournal SlotModel.FsRecovery.SysClose.call
leaf_journal_in Kernel.Proofs.Registry.PC.ReapJournal SlotModel.FsRecovery.SysClose.finish
leaf_journal_in Kernel.Proofs.Registry.PC.ReapJournal SlotModel.FsRecovery.SysClose.invalid
end Kernel.Proofs.Registry.PC.ReapJournal

namespace Kernel.Proofs.Direct.SlotModel.FsRecovery.Close.Reap
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
reap_release Kernel.Proofs.Direct.SlotModel.FsRecovery.Close for clearAvoid
end Kernel.Proofs.Direct.SlotModel.FsRecovery.Close.Reap
