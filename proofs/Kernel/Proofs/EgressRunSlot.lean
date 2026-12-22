import Kernel.Proofs.EgressRunRotate
import Kernel.Proofs.EgressRunSites
import Kernel.Proofs.EgressRunCompare
import Kernel.Proofs.UserMapRunSlotRegs

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 2400000

slot_rule PrepParams.RegStep.direct
slot_rule EgressRun.Literal.read
slot_rule EgressRun.limitLoad_ok
slot_rule EgressRun.limitCmp_ok
slot_rule EgressRun.wordOp_ok
slot_rule EgressRun.rol16_ok
slot_rule EgressRun.rol16X_ok
slot_rule EgressRun.or16_ok
slot_rule EgressRun.ip2065bb
slot_rule EgressRun.ip2065db
slot_rule EgressRun.ip206609
slot_rule EgressRun.ip206696
slot_rule EgressRun.ip2066ef
slot_rule EgressRun.ip206705
slot_rule EgressRun.ip206718
slot_rule EgressRun.ip206741
slot_rule EgressRun.ip2077e0
slot_rule EgressRun.ip2077e1
slot_rule EgressRun.ip2077e4
slot_rule EgressRun.ip2077eb
slot_rule EgressRun.ip2077f2
slot_rule EgressRun.ip2077f9
slot_rule EgressRun.ip2077fc
slot_rule EgressRun.ip207800
slot_rule EgressRun.ip207802
slot_rule EgressRun.ip207809
slot_rule EgressRun.ip20780b
slot_rule EgressRun.ip20780e
slot_rule EgressRun.ip207810
slot_rule EgressRun.ip207813
slot_rule EgressRun.ip207815
slot_rule EgressRun.ip207818
slot_rule EgressRun.ip20781f
slot_rule EgressRun.ip207822
slot_rule EgressRun.ip207829
slot_rule EgressRun.ip20782e
slot_rule EgressRun.ip20782f
slot_rule EgressRun.ip20951e
slot_rule EgressRun.ip209523
slot_rule EgressRun.ip209526
slot_rule EgressRun.ip20952c
slot_rule EgressRun.ip20952f

end Kernel.Proofs.Direct.SlotModel
