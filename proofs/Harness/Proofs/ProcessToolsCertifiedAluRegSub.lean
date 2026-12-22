import Harness.Proofs.ProcessToolsCertifiedAluRegCmpFrom007d

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384

namespace JobChannel.HTTPS.Agent.ProcessTools.Certified
open Harness.Proofs.ProcessSlotTransport

private def aluRegSubRows : List AluRow :=
  [.atOffset 0x8c (.sub_r32_r32_rex 0x44 0xc2 (by decide) rfl),
   .atOffset 0x120 (.sub_r32_r32_rex 0x44 0xc2 (by decide) rfl),
   .atOffset 0x23d (.sub_r32_r32 0xc2 rfl),
   .atOffset 0x2a6 (.sub_r32_r32 0xc2 rfl),
   .atOffset 0x368 (.sub_r32_r32_rex 0x44 0xcf (by decide) rfl),
   .atOffset 0x3da (.sub_r32_imm8_rex 0x41 0xe9 0x1 (by decide) rfl rfl),
   .atOffset 0x44d (.sub_r64_imm32 0x48 0xec 0x158 (by decide) rfl rfl),
   .atOffset 0x4d1 (.sub_r32_r32_rex 0x45 0xde (by decide) rfl),
   .atOffset 0x54b (.sub_r32_imm8_rex 0x41 0xeb 0x1 (by decide) rfl rfl),
   .atOffset 0x8bc (.sub_r64_r64 0x49 0xc4 (by decide) rfl),
   .atOffset 0xa3d (.sub_r64_imm8 0x48 0xec 0x28 (by decide) rfl rfl),
   .atOffset 0xb68 (.sub_r64_r64 0x4d 0xc1 (by decide) rfl),
   .atOffset 0xf6a (.sub_r32_r32_rex 0x44 0xc0 (by decide) rfl),
   .atOffset 0xfb7 (.sub_r32_r32 0xc8 rfl),
   .atOffset 0xfe0 (.sub_r32_r32_rex 0x44 0xd0 (by decide) rfl),
   .atOffset 0x1067 (.sub_r64_r64 0x4c 0xc2 (by decide) rfl),
   .atOffset 0x10be (.sub_r32_r32 0xc1 rfl),
   .atOffset 0x1274 (.sub_r64_imm8 0x48 0xec 0x20 (by decide) rfl rfl),
   .atOffset 0x12b6 (.sub_r32_r32_rex 0x41 0xc3 (by decide) rfl),
   .atOffset 0x1335 (.sub_r64_imm8 0x48 0xec 0x18 (by decide) rfl rfl),
   .atOffset 0x1373 (.sub_r32_r32_rex 0x41 0xc3 (by decide) rfl),
   .atOffset 0x1472 (.sub_r32_r32 0xc3 rfl),
   .atOffset 0x175d (.sub_r64_imm8 0x48 0xec 0x18 (by decide) rfl rfl),
   .atOffset 0x18ad (.sub_r64_imm32 0x48 0xec 0x98 (by decide) rfl rfl),
   .atOffset 0x1cda (.sub_r64_r64 0x49 0xdd (by decide) rfl),
   .atOffset 0x1e30 (.sub_r64_r64 0x4c 0xc2 (by decide) rfl)]

def aluRegSub : List Nat := aluRegSubRows.map AluRow.offset

theorem aluRegSub_cert (i : Nat) (h : i ∈ aluRegSub) : CertAt i := by
  have checked : aluRegSubRows.all AluRow.check = true := by kernel_rfl
  exact AluRow.cert checked h

end JobChannel.HTTPS.Agent.ProcessTools.Certified
