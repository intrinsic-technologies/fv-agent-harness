import Kernel.Proofs.ProcRecoveryColdStack
import Kernel.Proofs.RoleLoaderJournalFrames

namespace Kernel.Proofs.Direct.SlotModel
open X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

slot_rule RoleLoader.ip2016fd
slot_rule RoleLoader.ip201700
slot_rule RoleLoader.ip201703
slot_rule RoleLoader.ip201709
slot_rule RoleLoader.ip20170d
slot_rule RoleLoader.ip201717
slot_rule RoleLoader.ip20171a
slot_rule RoleLoader.ip20171d
slot_rule RoleLoader.ip20186f
slot_rule RoleLoader.ip201872
end Kernel.Proofs.Direct.SlotModel
