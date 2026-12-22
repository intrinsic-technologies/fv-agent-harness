import Harness.Proofs.ProcessToolsCertifiedAluRegAnd

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384

namespace JobChannel.HTTPS.Agent.ProcessTools.Certified
open Harness.Proofs.ProcessSlotTransport

private def shiftShlRows : List LogicRow :=
  [.noFlags 0xbf8 [0x41, 0xc1, 0xe1, 0x4]
     (fun _ => ⟨_, .shl_r32_imm8_rex 0x41 0xe1 0x4 (by decide) rfl rfl⟩),
   .noFlags 0xd33 [0x41, 0xc1, 0xe5, 0xa]
     (fun _ => ⟨_, .shl_r32_imm8_rex 0x41 0xe5 0xa (by decide) rfl rfl⟩),
   .noFlags 0xdd6 [0xc1, 0xe1, 0x6]
     (fun _ => ⟨_, .shl_r32_imm8 0xe1 0x6 rfl rfl⟩),
   .noFlags 0xe68 [0xc1, 0xe1, 0x4]
     (fun _ => ⟨_, .shl_r32_imm8 0xe1 0x4 rfl rfl⟩),
   .noFlags 0x1773 [0x49, 0xc1, 0xe6, 0x5]
     (fun _ => ⟨_, .shl_r64_imm8 0x49 0xe6 0x5 (by decide) rfl rfl⟩)]

def shiftShl : List Nat := shiftShlRows.map LogicRow.offset

theorem shiftShl_cert (i : Nat) (h : i ∈ shiftShl) : CertAt i := by
  have checked : shiftShlRows.all LogicRow.check = true := by kernel_rfl
  exact LogicRow.cert checked h

end JobChannel.HTTPS.Agent.ProcessTools.Certified
