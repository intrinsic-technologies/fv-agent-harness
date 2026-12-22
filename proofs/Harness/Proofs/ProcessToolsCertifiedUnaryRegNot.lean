import Harness.Proofs.ProcessToolsCertifiedAluRegAnd

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384

namespace JobChannel.HTTPS.Agent.ProcessTools.Certified
open Harness.Proofs.ProcessSlotTransport

private def unaryRegNotRows : List LogicRow :=
  [.noFlags 0x113f [0x49, 0xf7, 0xd2]
     (fun _ => ⟨_, .not_r64 0x49 0xd2 (by decide) rfl rfl⟩),
   .noFlags 0x11ba [0x49, 0xf7, 0xd2]
     (fun _ => ⟨_, .not_r64 0x49 0xd2 (by decide) rfl rfl⟩),
   .noFlags 0x121f [0x49, 0xf7, 0xd1]
     (fun _ => ⟨_, .not_r64 0x49 0xd1 (by decide) rfl rfl⟩),
   .noFlags 0x12e0 [0x49, 0xf7, 0xd2]
     (fun _ => ⟨_, .not_r64 0x49 0xd2 (by decide) rfl rfl⟩),
   .noFlags 0x13a0 [0x49, 0xf7, 0xd2]
     (fun _ => ⟨_, .not_r64 0x49 0xd2 (by decide) rfl rfl⟩),
   .noFlags 0x13f8 [0x49, 0xf7, 0xd2]
     (fun _ => ⟨_, .not_r64 0x49 0xd2 (by decide) rfl rfl⟩),
   .noFlags 0x1499 [0x48, 0xf7, 0xd6]
     (fun _ => ⟨_, .not_r64 0x48 0xd6 (by decide) rfl rfl⟩),
   .noFlags 0x1546 [0x48, 0xf7, 0xd3]
     (fun _ => ⟨_, .not_r64 0x48 0xd3 (by decide) rfl rfl⟩)]

def unaryRegNot : List Nat := unaryRegNotRows.map LogicRow.offset

theorem unaryRegNot_cert (i : Nat) (h : i ∈ unaryRegNot) : CertAt i := by
  have checked : unaryRegNotRows.all LogicRow.check = true := by kernel_rfl
  exact LogicRow.cert checked h

end JobChannel.HTTPS.Agent.ProcessTools.Certified
