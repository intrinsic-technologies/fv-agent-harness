import Kernel.Proofs.SlotModelDma
import Kernel.Proofs.NetRunStoreSites

namespace Kernel.Proofs.Direct.SlotModel
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

slot_rule NetRun.dmaImm32_ok
slot_rule NetRun.dma8X_ok
slot_rule NetRun.dma32X_ok
slot_rule NetRun.dma16X_ok
slot_rule NetRun.dmaImm16X_ok
slot_rule NetRun.ip209547
slot_rule NetRun.ip209551
slot_rule NetRun.ip20955b
slot_rule NetRun.ip20957d
slot_rule NetRun.ip209834
slot_rule NetRun.ip20983f
slot_rule NetRun.ip209848
slot_rule NetRun.ip209850
slot_rule NetRun.ip209870

end Kernel.Proofs.Direct.SlotModel
