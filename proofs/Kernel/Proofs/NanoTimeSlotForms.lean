import Kernel.Proofs.SlotModel
import Kernel.Proofs.NanoTimeSysParts

namespace Kernel.Proofs.Direct.SlotModel
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware Kernel.Proofs.Direct.Schedule.SlotMem LeafMem
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

slot_rule Form.subLoad64_ok
slot_rule Form.div64_ok
slot_rule Form.imul64Imm32_ok
slot_rule Form.mul64_ok
slot_rule Form.addLoad64_ok

slot_rule Clock.ip2074f0
slot_rule Clock.ip2074f2
slot_rule Clock.ip2074f6
slot_rule Clock.ip2074f9

slot_rule NanoTime.ip206dcc
slot_rule NanoTime.ip206dd3
slot_rule NanoTime.ip206dda
slot_rule NanoTime.ip206ddc
slot_rule NanoTime.ip206ddf
slot_rule NanoTime.ip206de6
slot_rule NanoTime.ip206ded
slot_rule NanoTime.ip206def

slot_rule NanoTime.Sys.ip206da0
slot_rule NanoTime.Sys.ip206da7
slot_rule NanoTime.Sys.ip206dab
slot_rule NanoTime.Sys.ip206db1
slot_rule NanoTime.Sys.ip206db2
slot_rule NanoTime.Sys.ip206db5
slot_rule NanoTime.Sys.ip206db7
slot_rule NanoTime.Sys.ip206db9
slot_rule NanoTime.Sys.ip206dba
slot_rule NanoTime.Sys.ip206dbe
slot_rule NanoTime.Sys.ip206dc1
slot_rule NanoTime.Sys.ip206dc4
slot_rule NanoTime.Sys.ip206dc7
slot_rule NanoTime.Sys.ip206df2
slot_rule NanoTime.Sys.ip206df5
slot_rule NanoTime.Sys.ip206df8
slot_rule NanoTime.Sys.ip206dfb
slot_rule NanoTime.Sys.ip206dff
slot_rule NanoTime.Sys.ip206e09
slot_rule NanoTime.Sys.ip206e0c
slot_rule NanoTime.Sys.ip206e10
slot_rule NanoTime.Sys.ip206e14
slot_rule NanoTime.Sys.ip206e1e
slot_rule NanoTime.Sys.ip206e22
slot_rule NanoTime.Sys.ip206e25
slot_rule NanoTime.Sys.ip206e27
slot_rule NanoTime.Sys.ip206e2e
slot_rule NanoTime.Sys.ip206e32
slot_rule NanoTime.Sys.ip206e36
slot_rule NanoTime.Sys.ip206e3b
slot_rule NanoTime.Sys.ip206e3e
slot_rule NanoTime.Sys.ip206e41
slot_rule NanoTime.Sys.ip206e46
slot_rule NanoTime.Sys.ip206e4a
slot_rule NanoTime.Sys.ip206e4b
slot_rule NanoTime.Sys.ip206e4d
slot_rule NanoTime.Sys.ip206e4f
slot_rule NanoTime.Sys.ip206e50

end Kernel.Proofs.Direct.SlotModel
