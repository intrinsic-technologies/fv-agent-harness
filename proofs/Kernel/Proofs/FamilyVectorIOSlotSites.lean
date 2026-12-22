import Kernel.Proofs.FamilyVectorIOSites
import Kernel.Proofs.SlotModelForms
import Kernel.Proofs.FamilyPathsResolveSites
import Kernel.Proofs.EgressRunMacSites
import Kernel.Proofs.ColdGuardRngWriteForms
import Kernel.Proofs.NetRunLegacy
import Kernel.Proofs.UserCopyRunSlotStack
import Kernel.Proofs.RandomRunSlotCore

namespace Kernel.Proofs.Direct.SlotModel
open X86 X86.Helpers X86.Machine X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

slot_rule Form.imm83_ok
slot_rule Form.setByte_ok
slot_rule Form.add32_ok

namespace VectorIO

theorem ip2028cd : Site 0x2028cd (Form.subImm32 0x48 0xec 0x108) :=
  ⟨Form.subImm32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2029cd : Site 0x2029cd (Form.subImm32 0x48 0xec 0x108) :=
  ⟨Form.subImm32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

end VectorIO
slot_rule VectorIO.readvSaveSites
slot_rule VectorIO.readvPopSites
slot_rule VectorIO.ip2028d4
slot_rule VectorIO.ip2028d8
slot_rule VectorIO.ip2028df
slot_rule VectorIO.ip2028e3
slot_rule VectorIO.ip2028e9
slot_rule VectorIO.ip2028ec
slot_rule VectorIO.ip2028ef
slot_rule VectorIO.ip2028f3
slot_rule VectorIO.ip2028fa
slot_rule VectorIO.ip2028ff
slot_rule VectorIO.ip202906
slot_rule VectorIO.ip202909
slot_rule VectorIO.ip20290f
slot_rule VectorIO.ip202912
slot_rule VectorIO.ip202918
slot_rule VectorIO.ip20291f
slot_rule VectorIO.ip202922
slot_rule VectorIO.ip202930
slot_rule VectorIO.ip202934
slot_rule VectorIO.ip202937
slot_rule VectorIO.ip20293a
slot_rule VectorIO.ip20293e
slot_rule VectorIO.ip202943
slot_rule VectorIO.ip20294d
slot_rule VectorIO.ip202950
slot_rule VectorIO.ip202952
slot_rule VectorIO.ip202955
slot_rule VectorIO.ip202957
slot_rule VectorIO.ip20295a
slot_rule VectorIO.ip20295c
slot_rule VectorIO.ip20295f
slot_rule VectorIO.ip202962
slot_rule VectorIO.ip202965
slot_rule VectorIO.ip202967
slot_rule VectorIO.ip202969
slot_rule VectorIO.ip20296b
slot_rule VectorIO.ip202970
slot_rule VectorIO.ip202973
slot_rule VectorIO.ip202977
slot_rule VectorIO.ip20297c
slot_rule VectorIO.ip20297e
slot_rule VectorIO.ip202981
slot_rule VectorIO.ip202983
slot_rule VectorIO.ip202985
slot_rule VectorIO.ip202989
slot_rule VectorIO.ip20298c
slot_rule VectorIO.ip20298e
slot_rule VectorIO.ip202993
slot_rule VectorIO.ip202996
slot_rule VectorIO.ip20299a
slot_rule VectorIO.ip20299c
slot_rule VectorIO.ip20299f
slot_rule VectorIO.ip2029a2
slot_rule VectorIO.writevSaveSites
slot_rule VectorIO.writevPopSites
slot_rule VectorIO.ip2029d4
slot_rule VectorIO.ip2029d8
slot_rule VectorIO.ip2029df
slot_rule VectorIO.ip2029e3
slot_rule VectorIO.ip2029e9
slot_rule VectorIO.ip2029ec
slot_rule VectorIO.ip2029ef
slot_rule VectorIO.ip2029f3
slot_rule VectorIO.ip2029fa
slot_rule VectorIO.ip2029ff
slot_rule VectorIO.ip202a06
slot_rule VectorIO.ip202a09
slot_rule VectorIO.ip202a0f
slot_rule VectorIO.ip202a12
slot_rule VectorIO.ip202a18
slot_rule VectorIO.ip202a1f
slot_rule VectorIO.ip202a22
slot_rule VectorIO.ip202a30
slot_rule VectorIO.ip202a34
slot_rule VectorIO.ip202a37
slot_rule VectorIO.ip202a3a
slot_rule VectorIO.ip202a3e
slot_rule VectorIO.ip202a43
slot_rule VectorIO.ip202a4d
slot_rule VectorIO.ip202a50
slot_rule VectorIO.ip202a52
slot_rule VectorIO.ip202a55
slot_rule VectorIO.ip202a57
slot_rule VectorIO.ip202a5a
slot_rule VectorIO.ip202a5c
slot_rule VectorIO.ip202a5f
slot_rule VectorIO.ip202a62
slot_rule VectorIO.ip202a65
slot_rule VectorIO.ip202a67
slot_rule VectorIO.ip202a69
slot_rule VectorIO.ip202a6b
slot_rule VectorIO.ip202a70
slot_rule VectorIO.ip202a73
slot_rule VectorIO.ip202a77
slot_rule VectorIO.ip202a7c
slot_rule VectorIO.ip202a7e
slot_rule VectorIO.ip202a81
slot_rule VectorIO.ip202a83
slot_rule VectorIO.ip202a85
slot_rule VectorIO.ip202a89
slot_rule VectorIO.ip202a8c
slot_rule VectorIO.ip202a8e
slot_rule VectorIO.ip202a93
slot_rule VectorIO.ip202a96
slot_rule VectorIO.ip202a9a
slot_rule VectorIO.ip202a9c
slot_rule VectorIO.ip202a9f
slot_rule VectorIO.ip202aa2

end Kernel.Proofs.Direct.SlotModel
