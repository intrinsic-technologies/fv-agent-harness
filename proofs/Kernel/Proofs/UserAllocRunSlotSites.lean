import Kernel.Proofs.UserMapRunSlotRegs
import Kernel.Proofs.UserAllocRunHugeSites
import Kernel.Proofs.UserAllocRunMunmapBodySites
import Kernel.Proofs.UserAllocRunMunmapHugeSites
import Kernel.Proofs.UserAllocRunMunmapSites

namespace Kernel.Proofs.Direct.SlotModel
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

slot_rule UserAlloc.ip201340
slot_rule UserAlloc.ip201341
slot_rule UserAlloc.ip201344
slot_rule UserAlloc.ip201347
slot_rule UserAlloc.ip20134b
slot_rule UserAlloc.ip20134d
slot_rule UserAlloc.ip201350
slot_rule UserAlloc.ip201352
slot_rule UserAlloc.ip201353
slot_rule UserAlloc.ip201358
slot_rule UserAlloc.ip20135f
slot_rule UserAlloc.ip201360

slot_rule UserAlloc.ip207830
slot_rule UserAlloc.ip207831
slot_rule UserAlloc.ip207834
slot_rule UserAlloc.ip207839
slot_rule UserAlloc.ip20783c
slot_rule UserAlloc.ip207840
slot_rule UserAlloc.ip207846
slot_rule UserAlloc.ip20784e
slot_rule UserAlloc.ip207855
slot_rule UserAlloc.ip20785b
slot_rule UserAlloc.ip207862
slot_rule UserAlloc.ip207866
slot_rule UserAlloc.ip20786d
slot_rule UserAlloc.ip207872
slot_rule UserAlloc.ip207876
slot_rule UserAlloc.ip20787a
slot_rule UserAlloc.ip20787b

slot_rule UserAlloc.ip20ba90
slot_rule UserAlloc.ip20ba91
slot_rule UserAlloc.ip20ba94
slot_rule UserAlloc.ip20ba96
slot_rule UserAlloc.ip20ba98
slot_rule UserAlloc.ip20ba99
slot_rule UserAlloc.ip20ba9a
slot_rule UserAlloc.ip20ba9d
slot_rule UserAlloc.ip20baa1
slot_rule UserAlloc.ip20baa5
slot_rule UserAlloc.ip20baa7
slot_rule UserAlloc.ip20bab1
slot_rule UserAlloc.ip20bab4
slot_rule UserAlloc.ip20bab7
slot_rule UserAlloc.ip20bab9
slot_rule UserAlloc.ip20bac7
slot_rule UserAlloc.ip20bacc
slot_rule UserAlloc.ip20bace
slot_rule UserAlloc.ip20bad1
slot_rule UserAlloc.ip20bad4
slot_rule UserAlloc.ip20bad7
slot_rule UserAlloc.ip20badc
slot_rule UserAlloc.ip20badf
slot_rule UserAlloc.ip20bae2
slot_rule UserAlloc.ip20bae6
slot_rule UserAlloc.ip20baed
slot_rule UserAlloc.ip20bb2f
slot_rule UserAlloc.ip20bb31
slot_rule UserAlloc.ip20bb35
slot_rule UserAlloc.ip20bb36
slot_rule UserAlloc.ip20bb38
slot_rule UserAlloc.ip20bb3a
slot_rule UserAlloc.ip20bb3b

slot_rule UserAlloc.ip20baef
slot_rule UserAlloc.ip20baf2
slot_rule UserAlloc.ip20bafa
slot_rule UserAlloc.ip20bafc
slot_rule UserAlloc.ip20bb06
slot_rule UserAlloc.ip20bb09
slot_rule UserAlloc.ip20bb0c
slot_rule UserAlloc.ip20bb0e
slot_rule UserAlloc.ip20bb11
slot_rule UserAlloc.ip20bb14
slot_rule UserAlloc.ip20bb16
slot_rule UserAlloc.ip20bb19
slot_rule UserAlloc.ip20bb27
slot_rule UserAlloc.ip20bb2a

end Kernel.Proofs.Direct.SlotModel
