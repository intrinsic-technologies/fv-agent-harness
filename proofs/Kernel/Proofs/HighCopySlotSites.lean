import Kernel.Proofs.SlotModel
import Kernel.Proofs.HighCopyHugeLoop

namespace Kernel.Proofs.Direct.SlotModel
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

slot_rule PrepCopy.Bus.ip206e60
slot_rule PrepCopy.Bus.ip206e61
slot_rule PrepCopy.Bus.ip206e64
slot_rule PrepCopy.Bus.ip206e67
slot_rule PrepCopy.Bus.ip206e6a
slot_rule PrepCopy.Bus.ip206e6c
slot_rule PrepCopy.Bus.ip206e6e
slot_rule PrepCopy.Bus.ip206e78
slot_rule PrepCopy.Bus.ip206e7b
slot_rule PrepCopy.Bus.ip206e7e
slot_rule PrepCopy.Bus.ip206e80
slot_rule PrepCopy.Bus.ip206e81

slot_rule Fill.ip206ef0
slot_rule Fill.ip206ef1
slot_rule Fill.ip206ef4
slot_rule Fill.ip206ef7
slot_rule Fill.ip206efa
slot_rule Fill.ip206efc
slot_rule Fill.ip206efe
slot_rule Fill.ip206f04
slot_rule Fill.ip206f07
slot_rule Fill.ip206f0a
slot_rule Fill.ip206f0c
slot_rule Fill.ip206f0d

slot_rule ZeroPage.ip206f40
slot_rule ZeroPage.ip206f41
slot_rule ZeroPage.ip206f44
slot_rule ZeroPage.ip206f47
slot_rule ZeroPage.ip206f4b
slot_rule ZeroPage.ip206f55
slot_rule ZeroPage.ip206f58
slot_rule ZeroPage.ip206f5b
slot_rule ZeroPage.ip206f5f
slot_rule ZeroPage.ip206f61
slot_rule ZeroPage.ip206f78
slot_rule ZeroPage.ip206f7b
slot_rule ZeroPage.ip206f82
slot_rule ZeroPage.ip206f84
slot_rule ZeroPage.ip206f85

slot_rule HighCopy.ip205480
slot_rule HighCopy.ip207a2b
slot_rule HighCopy.ip2036e9

slot_rule HighCopy.ip207a20
slot_rule HighCopy.ip207a24
slot_rule HighCopy.ip207a30
slot_rule HighCopy.ip207a37
slot_rule HighCopy.ip207a3e

slot_rule PrepCopy.Bus.entry
slot_rule HighCopy.framed
slot_rule HighCopy.saved
slot_rule HighCopy.copy_tail
slot_rule HighCopy.zero_entry_high
slot_rule HighCopy.huge_args
slot_rule HighCopy.huge_memory
slot_rule HighCopy.huge_tail

end Kernel.Proofs.Direct.SlotModel
