import Kernel.Proofs.DwordCompareNetwork
import Kernel.Proofs.ProcessRunSlot
import Kernel.Proofs.UserMapRunSlotRegs

namespace Kernel.Proofs.Direct.SlotModel
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

slot_rule DwordCompare.ip201839
slot_rule DwordCompare.ip20184b
slot_rule DwordCompare.ip209496
slot_rule DwordCompare.ip2094b6
slot_rule DwordCompare.ip2094bd
slot_rule DwordCompare.ip2094c3
slot_rule DwordCompare.ip2094ca
slot_rule DwordCompare.ip209690
slot_rule DwordCompare.ip2096d0
slot_rule DwordCompare.ip2096d7
slot_rule DwordCompare.ip2096e4
slot_rule DwordCompare.ip2096eb

slot_rule DwordCompare.txCap
slot_rule DwordCompare.rxCap
slot_rule DwordCompare.online
slot_rule DwordCompare.txOnline
slot_rule DwordCompare.rxOnline

end Kernel.Proofs.Direct.SlotModel
