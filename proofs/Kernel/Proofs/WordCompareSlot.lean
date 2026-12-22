import Kernel.Proofs.WordCompare
import Kernel.Proofs.SlotModel

namespace Kernel.Proofs.Direct.SlotModel
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

slot_rule WordCompare.Op.Raw.bus
slot_rule WordCompare.Op.Raw.verified
slot_rule WordCompare.imm8_ok
slot_rule WordCompare.imm8X_ok
slot_rule WordCompare.regMem_ok
slot_rule WordCompare.ip205fcc
slot_rule WordCompare.ip205fda
slot_rule WordCompare.ip205fe8
slot_rule WordCompare.ip209f0c
slot_rule WordCompare.ip2066f5
slot_rule WordCompare.ip202140
slot_rule WordCompare.ip202d20
slot_rule WordCompare.ip202d60
slot_rule WordCompare.ip202f30
slot_rule WordCompare.rip

end Kernel.Proofs.Direct.SlotModel
