import Harness.Proofs.ProcessToolsCertifiedAluRegCmpFrom007d

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384

namespace JobChannel.HTTPS.Agent.ProcessTools.Certified
open Harness.Proofs.ProcessSlotTransport

private def aluRegCmpFrom1879Rows : List AluRow :=
  [.atOffset 0x1879 (.cmp_r64_imm8 0x48 0xfb 0x4 (by decide) rfl rfl),
   .atOffset 0x18e1 (.cmp_r32_imm8 0xfb 0x2 rfl rfl),
   .atOffset 0x18f2 (.cmp_r32_imm8 0xfb 0x1 rfl rfl),
   .atOffset 0x18fb (.cmp_r32_imm8 0xfb 0x2 rfl rfl),
   .atOffset 0x19b3 (.cmp_r32_imm8 0xfb 0x3 rfl rfl),
   .atOffset 0x19bc (.cmp_r32_imm8 0xfb 0x4 rfl rfl),
   .atOffset 0x19c5 (.cmp_r32_imm8 0xfb 0x5 rfl rfl),
   .atOffset 0x1ab6 (.cmp_r64_r64 0x4c 0xe3 (by decide) rfl),
   .atOffset 0x1b72 (.cmp_eax_imm32 0x4000),
   .atOffset 0x1cc9 (.cmp_r64_imm8 0x48 0xf8 0xf5 (by decide) rfl rfl),
   .atOffset 0x1cdd (.cmp_r64_r64 0x4c 0xe8 (by decide) rfl),
   .atOffset 0x1d2f (.cmp_r64_imm8 0x48 0xf8 0xf5 (by decide) rfl rfl),
   .atOffset 0x1d35 (.cmp_r64_r64 0x4c 0xf0 (by decide) rfl),
   .atOffset 0x1e22 (.cmp_r64_imm32 0x49 0xfc 0x3fc1 (by decide) rfl rfl),
   .atOffset 0x1e8f (.cmp_r64_imm8 0x48 0xf9 0xfc (by decide) rfl rfl),
   .atOffset 0x1e9c (.cmp_r64_imm8 0x48 0xf8 0x4 (by decide) rfl rfl),
   .atOffset 0x1ea6 (.cmp_r8_imm8 0xf9 0x30 rfl rfl (by decide)),
   .atOffset 0x1ed6 (.cmp_r32_imm8_rex 0x41 0xff 0x2 (by decide) rfl rfl),
   .atOffset 0x1f63 (.cmp_r8_imm8_rex 0x40 0xfe 0xf7 (by decide) rfl rfl),
   .atOffset 0x20e6 (.cmp_r32_imm8 0xff 0x3 rfl rfl),
   .atOffset 0x22e4 (.cmp_r64_imm8 0x48 0xfb 0xf3 (by decide) rfl rfl),
   .atOffset 0x22ea (.cmp_r64_imm8 0x48 0xfb 0xfe (by decide) rfl rfl),
   .atOffset 0x22f0 (.cmp_r64_imm8 0x48 0xfb 0xff (by decide) rfl rfl)]

def aluRegCmpFrom1879 : List Nat := aluRegCmpFrom1879Rows.map AluRow.offset

theorem aluRegCmpFrom1879_cert (i : Nat) (h : i ∈ aluRegCmpFrom1879) : CertAt i := by
  have checked : aluRegCmpFrom1879Rows.all AluRow.check = true := by kernel_rfl
  exact AluRow.cert checked h

end JobChannel.HTTPS.Agent.ProcessTools.Certified
