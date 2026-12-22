import Harness.Proofs.ProcessToolsCertifiedAluRegCmpFrom007d

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384

namespace JobChannel.HTTPS.Agent.ProcessTools.Certified
open Harness.Proofs.ProcessSlotTransport

private def aluRegCmpFrom0877Rows : List AluRow :=
  [.atOffset 0x877 (.cmp_r8_imm8 0xf9 0x2e rfl rfl (by decide)),
   .atOffset 0x87e (.cmp_r8_imm8 0xf9 0x2e rfl rfl (by decide)),
   .atOffset 0x88f (.cmp_r64_imm8 0x49 0xf8 0x6 (by decide) rfl rfl),
   .atOffset 0x8b3 (.cmp_r64_imm8 0x49 0xf9 0x3c (by decide) rfl rfl),
   .atOffset 0x8c2 (.cmp_r64_imm32 0x49 0xfc 0x105 (by decide) rfl rfl),
   .atOffset 0x90a (.cmp_r64_imm8 0x48 0xf8 0xfc (by decide) rfl rfl),
   .atOffset 0x951 (.cmp_r64_imm8 0x49 0xf8 0x5 (by decide) rfl rfl),
   .atOffset 0x958 (.cmp_r64_imm32 0x49 0xf8 0xff (by decide) rfl rfl),
   .atOffset 0x9b3 (.cmp_r64_r64 0x48 0xc1 (by decide) rfl),
   .atOffset 0x9c5 (.cmp_r64_r64 0x48 0xc2 (by decide) rfl),
   .atOffset 0x9de (.cmp_r64_r64 0x48 0xc1 (by decide) rfl),
   .atOffset 0xa48 (.cmp_r64_r64 0x48 0xc1 (by decide) rfl),
   .atOffset 0xa71 (.cmp_r64_r64 0x48 0xc1 (by decide) rfl),
   .atOffset 0xa79 (.cmp_r64_r64 0x48 0xc1 (by decide) rfl),
   .atOffset 0xac1 (.cmp_r64_r64 0x48 0xca (by decide) rfl),
   .atOffset 0xad5 (.cmp_r8_imm8_rex 0x41 0xf9 0x22 (by decide) rfl rfl),
   .atOffset 0xaec (.cmp_r64_r64 0x48 0xd1 (by decide) rfl),
   .atOffset 0xb11 (.cmp_r64_r64 0x48 0xd1 (by decide) rfl),
   .atOffset 0xb22 (.cmp_r8_imm8_rex 0x41 0xf9 0x20 (by decide) rfl rfl),
   .atOffset 0xb28 (.cmp_r8_imm8_rex 0x41 0xf9 0x5c (by decide) rfl rfl),
   .atOffset 0xb2e (.cmp_r64_r64 0x49 0xc8 (by decide) rfl),
   .atOffset 0xb43 (.cmp_r32_imm8_rex 0x41 0xfd 0x65 (by decide) rfl rfl),
   .atOffset 0xb49 (.cmp_r32_imm8_rex 0x41 0xfd 0x71 (by decide) rfl rfl),
   .atOffset 0xb4f (.cmp_r32_imm8_rex 0x41 0xfd 0x72 (by decide) rfl rfl),
   .atOffset 0xb55 (.cmp_r32_imm8_rex 0x41 0xfd 0x74 (by decide) rfl rfl),
   .atOffset 0xb5b (.cmp_r32_imm8_rex 0x41 0xfd 0x75 (by decide) rfl rfl),
   .atOffset 0xb6b (.cmp_r64_imm8 0x49 0xf9 0x4 (by decide) rfl rfl),
   .atOffset 0xb81 (.cmp_r32_imm8 0xf9 0x3a rfl rfl),
   .atOffset 0xb8c (.cmp_r32_imm8_rex 0x41 0xfd 0x62 (by decide) rfl rfl),
   .atOffset 0xb9e (.cmp_r32_imm8_rex 0x41 0xfd 0x66 (by decide) rfl rfl),
   .atOffset 0xba4 (.cmp_r32_imm8_rex 0x41 0xfd 0x6e (by decide) rfl rfl),
   .atOffset 0xc00 (.cmp_r8_imm8_rex 0x41 0xfc 0x9 (by decide) rfl rfl),
   .atOffset 0xc13 (.cmp_r8_imm8_rex 0x41 0xfc 0x5 (by decide) rfl rfl),
   .atOffset 0xc26 (.cmp_r8_imm8_rex 0x41 0xfc 0x5 (by decide) rfl rfl),
   .atOffset 0xc48 (.cmp_r32_imm8_rex 0x41 0xfa 0x3 (by decide) rfl rfl),
   .atOffset 0xc5a (.cmp_r32_imm8_rex 0x41 0xfb 0x4 (by decide) rfl rfl),
   .atOffset 0xc9d (.cmp_r32_imm32 0xfa 0xdc00 rfl rfl),
   .atOffset 0xca9 (.cmp_r32_imm32 0xfa 0xd800 rfl rfl),
   .atOffset 0xcb8 (.cmp_r64_r64 0x49 0xc8 (by decide) rfl),
   .atOffset 0xcd4 (.cmp_r64_r64 0x49 0xc9 (by decide) rfl),
   .atOffset 0xd0b (.cmp_r32_imm32 0xf9 0xdc00 rfl rfl),
   .atOffset 0xd1a (.cmp_r32_imm32 0xf9 0xdfff rfl rfl),
   .atOffset 0xd65 (.cmp_r32_imm32_rex 0x41 0xfd 0x10000 (by decide) rfl rfl),
   .atOffset 0xd7c (.cmp_r32_imm32_rex 0x41 0xfd 0x800 (by decide) rfl rfl),
   .atOffset 0xd85 (.cmp_r32_imm32_rex 0x41 0xfd 0x80 (by decide) rfl rfl),
   .atOffset 0xd94 (.cmp_r32_imm32_rex 0x41 0xfd 0x800 (by decide) rfl rfl),
   .atOffset 0xd9d (.cmp_r32_imm32_rex 0x41 0xfd 0x10000 (by decide) rfl rfl),
   .atOffset 0xdbd (.cmp_r32_imm32_rex 0x41 0xfd 0x80 (by decide) rfl rfl),
   .atOffset 0xdcc (.cmp_r32_imm32_rex 0x41 0xfd 0x800 (by decide) rfl rfl),
   .atOffset 0xe39 (.cmp_r64_imm8 0x48 0xf9 0x4 (by decide) rfl rfl),
   .atOffset 0xe6f (.cmp_r8_imm8_rex 0x41 0xfa 0x9 (by decide) rfl rfl),
   .atOffset 0xe84 (.cmp_r8_imm8_rex 0x41 0xfa 0x5 (by decide) rfl rfl),
   .atOffset 0xea4 (.cmp_r8_imm8_rex 0x41 0xfa 0x5 (by decide) rfl rfl),
   .atOffset 0xeb8 (.cmp_r32_imm8_rex 0x41 0xf8 0x3 (by decide) rfl rfl),
   .atOffset 0xec9 (.cmp_r32_imm8_rex 0x41 0xf9 0x4 (by decide) rfl rfl),
   .atOffset 0xf0b (.cmp_r64_r64 0x48 0xca (by decide) rfl),
   .atOffset 0xf37 (.cmp_r64_r64 0x48 0xca (by decide) rfl),
   .atOffset 0xf59 (.cmp_r8_r8_rex 0x44 0xc0 (by decide) rfl),
   .atOffset 0xf61 (.cmp_r64_r64 0x48 0xca (by decide) rfl),
   .atOffset 0xfe3 (.cmp_r8_r8_rex 0x45 0xd1 (by decide) rfl)]

def aluRegCmpFrom0877 : List Nat := aluRegCmpFrom0877Rows.map AluRow.offset

theorem aluRegCmpFrom0877_cert (i : Nat) (h : i ∈ aluRegCmpFrom0877) : CertAt i := by
  have checked : aluRegCmpFrom0877Rows.all AluRow.check = true := by kernel_rfl
  exact AluRow.cert checked h

end JobChannel.HTTPS.Agent.ProcessTools.Certified
