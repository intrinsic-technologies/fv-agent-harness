import Harness.Proofs.ProcessToolsCertifiedAluRegCmpFrom007d

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384

namespace JobChannel.HTTPS.Agent.ProcessTools.Certified
open Harness.Proofs.ProcessSlotTransport

private def aluRegAddRows : List AluRow :=
  [.atOffset 0x70 (.add_r32_r32_rex 0x41 0xc0 (by decide) rfl),
   .atOffset 0xa0 (.add_r64_imm8 0x48 0xc6 0xd3 (by decide) rfl rfl),
   .atOffset 0x110 (.add_r32_r32_rex 0x41 0xc0 (by decide) rfl),
   .atOffset 0x132 (.add_r64_r64 0x4c 0xe6 (by decide) rfl),
   .atOffset 0x217 (.add_r64_imm8 0x48 0xc1 0x8 (by decide) rfl rfl),
   .atOffset 0x24f (.add_r64_imm8 0x48 0xc6 0xd3 (by decide) rfl rfl),
   .atOffset 0x271 (.add_r32_r32_rex 0x44 0xc0 (by decide) rfl),
   .atOffset 0x2b7 (.add_r64_r64 0x4c 0xd6 (by decide) rfl),
   .atOffset 0x2d8 (.add_r32_r32_rex 0x44 0xc8 (by decide) rfl),
   .atOffset 0x422 (.add_r64_imm8 0x48 0xc4 0x8 (by decide) rfl rfl),
   .atOffset 0x8f4 (.add_r64_imm32 0x48 0xc7 0xfffffe80 (by decide) rfl rfl),
   .atOffset 0x9da (.add_r64_imm8 0x48 0xc1 0x2 (by decide) rfl rfl),
   .atOffset 0xa0f (.add_r64_imm32 0x48 0xc4 0x158 (by decide) rfl rfl),
   .atOffset 0xbd9 (.add_r64_imm8 0x48 0xc2 0x3 (by decide) rfl rfl),
   .atOffset 0xc06 (.add_r32_r32_rex 0x45 0xd9 (by decide) rfl),
   .atOffset 0xc09 (.add_r32_imm8_rex 0x41 0xc1 0xd0 (by decide) rfl rfl),
   .atOffset 0xc19 (.add_r32_r32_rex 0x45 0xd9 (by decide) rfl),
   .atOffset 0xc1c (.add_r32_imm8_rex 0x41 0xc1 0xa9 (by decide) rfl rfl),
   .atOffset 0xc2c (.add_r32_r32_rex 0x45 0xd9 (by decide) rfl),
   .atOffset 0xc2f (.add_r32_imm8_rex 0x41 0xc1 0xc9 (by decide) rfl rfl),
   .atOffset 0xce8 (.add_r64_imm8 0x49 0xc0 0x2 (by decide) rfl rfl),
   .atOffset 0xd37 (.add_r32_r32_rex 0x41 0xcd (by decide) rfl),
   .atOffset 0xd3a (.add_r32_imm32_rex 0x41 0xc5 0xfca02400 (by decide) rfl rfl),
   .atOffset 0xe1e (.add_r64_imm8 0x48 0xc4 0x28 (by decide) rfl rfl),
   .atOffset 0xe75 (.add_r32_r32_rex 0x44 0xc9 (by decide) rfl),
   .atOffset 0xe78 (.add_r32_imm8 0xc1 0xd0 rfl rfl),
   .atOffset 0xe8a (.add_r32_r32_rex 0x44 0xc9 (by decide) rfl),
   .atOffset 0xe8d (.add_r32_imm8 0xc1 0xa9 rfl rfl),
   .atOffset 0xeaa (.add_r32_r32_rex 0x44 0xc9 (by decide) rfl),
   .atOffset 0xead (.add_r32_imm8 0xc1 0xc9 rfl rfl),
   .atOffset 0x10dc (.add_r64_r64 0x49 0xc0 (by decide) rfl),
   .atOffset 0x1115 (.add_r64_imm8 0x48 0xc4 0x8 (by decide) rfl rfl),
   .atOffset 0x1142 (.add_r64_r64 0x4d 0xc2 (by decide) rfl),
   .atOffset 0x11bd (.add_r64_r64 0x4d 0xc2 (by decide) rfl),
   .atOffset 0x1222 (.add_r64_r64 0x49 0xc9 (by decide) rfl),
   .atOffset 0x12a6 (.add_r64_r64 0x4d 0xd0 (by decide) rfl),
   .atOffset 0x12e3 (.add_r64_r64 0x49 0xf2 (by decide) rfl),
   .atOffset 0x1324 (.add_r64_imm8 0x48 0xc4 0x20 (by decide) rfl rfl),
   .atOffset 0x1381 (.add_r64_r64 0x49 0xc9 (by decide) rfl),
   .atOffset 0x13a3 (.add_r64_r64 0x49 0xd2 (by decide) rfl),
   .atOffset 0x13fb (.add_r64_r64 0x4d 0xc2 (by decide) rfl),
   .atOffset 0x147e (.add_r64_r64 0x49 0xca (by decide) rfl),
   .atOffset 0x149c (.add_r64_r64 0x48 0xce (by decide) rfl),
   .atOffset 0x14e5 (.add_r64_imm8 0x48 0xc4 0x18 (by decide) rfl rfl),
   .atOffset 0x1549 (.add_r64_r64 0x4c 0xdb (by decide) rfl),
   .atOffset 0x1883 (.add_r64_imm8 0x48 0xc4 0x18 (by decide) rfl rfl),
   .atOffset 0x1ab3 (.add_r64_r64 0x48 0xc3 (by decide) rfl),
   .atOffset 0x1abf (.add_r64_imm8 0x48 0xc6 0xb (by decide) rfl rfl),
   .atOffset 0x1cfa (.add_r64_r64 0x4c 0xeb (by decide) rfl),
   .atOffset 0x1e1f (.add_r64_r64 0x4d 0xc4 (by decide) rfl),
   .atOffset 0x1f6d (.add_r8_imm8 0xc1 0xd0 rfl rfl (by decide)),
   .atOffset 0x2088 (.add_r64_imm32 0x48 0xc4 0x98 (by decide) rfl rfl)]

def aluRegAdd : List Nat := aluRegAddRows.map AluRow.offset

theorem aluRegAdd_cert (i : Nat) (h : i ∈ aluRegAdd) : CertAt i := by
  have checked : aluRegAddRows.all AluRow.check = true := by kernel_rfl
  exact AluRow.cert checked h

end JobChannel.HTTPS.Agent.ProcessTools.Certified
