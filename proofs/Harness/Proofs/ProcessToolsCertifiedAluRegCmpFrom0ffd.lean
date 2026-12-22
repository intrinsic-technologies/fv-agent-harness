import Harness.Proofs.ProcessToolsCertifiedAluRegCmpFrom007d

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384

namespace JobChannel.HTTPS.Agent.ProcessTools.Certified
open Harness.Proofs.ProcessSlotTransport

private def aluRegCmpFrom0ffdRows : List AluRow :=
  [.atOffset 0xffd (.cmp_r64_r64 0x48 0xca (by decide) rfl),
   .atOffset 0x1074 (.cmp_r64_imm8 0x48 0xf8 0xf5 (by decide) rfl rfl),
   .atOffset 0x10a6 (.cmp_r64_imm8 0x48 0xf8 0xf5 (by decide) rfl rfl),
   .atOffset 0x1100 (.cmp_r64_r64 0x4d 0xc8 (by decide) rfl),
   .atOffset 0x1147 (.cmp_r64_r64 0x4d 0xc8 (by decide) rfl),
   .atOffset 0x114e (.cmp_r64_r64 0x48 0xd1 (by decide) rfl),
   .atOffset 0x117c (.cmp_r64_r64 0x48 0xca (by decide) rfl),
   .atOffset 0x11c2 (.cmp_r64_r64 0x4d 0xc8 (by decide) rfl),
   .atOffset 0x11cc (.cmp_r64_r64 0x48 0xca (by decide) rfl),
   .atOffset 0x11e7 (.cmp_r64_r64 0x48 0xd1 (by decide) rfl),
   .atOffset 0x11fc (.cmp_r64_r64 0x48 0xca (by decide) rfl),
   .atOffset 0x1227 (.cmp_r64_r64 0x4c 0xc1 (by decide) rfl),
   .atOffset 0x1257 (.cmp_r64_r64 0x48 0xd1 (by decide) rfl),
   .atOffset 0x12c4 (.cmp_r64_imm8 0x48 0xfe 0x9 (by decide) rfl rfl),
   .atOffset 0x12e8 (.cmp_r64_r64 0x4c 0xce (by decide) rfl),
   .atOffset 0x12ef (.cmp_r64_r64 0x4c 0xc2 (by decide) rfl),
   .atOffset 0x131b (.cmp_r64_r64 0x49 0xd0 (by decide) rfl),
   .atOffset 0x1384 (.cmp_r64_imm8 0x48 0xfe 0x9 (by decide) rfl rfl),
   .atOffset 0x13a8 (.cmp_r64_r64 0x48 0xf2 (by decide) rfl),
   .atOffset 0x13af (.cmp_r64_r64 0x4c 0xc9 (by decide) rfl),
   .atOffset 0x13db (.cmp_r64_r64 0x49 0xc9 (by decide) rfl),
   .atOffset 0x1400 (.cmp_r64_r64 0x4d 0xc8 (by decide) rfl),
   .atOffset 0x1437 (.cmp_r64_r64 0x49 0xd0 (by decide) rfl),
   .atOffset 0x1481 (.cmp_r64_imm8 0x48 0xfe 0x9 (by decide) rfl rfl),
   .atOffset 0x14a1 (.cmp_r64_r64 0x48 0xd1 (by decide) rfl),
   .atOffset 0x14a8 (.cmp_r64_r64 0x4c 0xd0 (by decide) rfl),
   .atOffset 0x14dc (.cmp_r64_r64 0x49 0xc2 (by decide) rfl),
   .atOffset 0x1514 (.cmp_r64_imm8 0x48 0xf8 0x1 (by decide) rfl rfl),
   .atOffset 0x154c (.cmp_r64_r64 0x4d 0xf3 (by decide) rfl),
   .atOffset 0x1597 (.cmp_r64_r64 0x49 0xdb (by decide) rfl),
   .atOffset 0x15b4 (.cmp_r64_imm8 0x48 0xff 0xf1 (by decide) rfl rfl),
   .atOffset 0x15ba (.cmp_r64_imm8 0x48 0xff 0xf6 (by decide) rfl rfl),
   .atOffset 0x15c0 (.cmp_r64_imm8 0x48 0xff 0xf3 (by decide) rfl rfl),
   .atOffset 0x15ca (.cmp_r64_imm8 0x48 0xff 0xf4 (by decide) rfl rfl),
   .atOffset 0x15d4 (.cmp_r64_imm8 0x48 0xff 0xf5 (by decide) rfl rfl),
   .atOffset 0x15de (.cmp_r64_imm8 0x48 0xff 0xf6 (by decide) rfl rfl),
   .atOffset 0x15f1 (.cmp_r64_imm8 0x48 0xff 0xe7 (by decide) rfl rfl),
   .atOffset 0x15f7 (.cmp_r64_imm8 0x48 0xff 0xea (by decide) rfl rfl),
   .atOffset 0x1601 (.cmp_r64_imm8 0x48 0xff 0xeb (by decide) rfl rfl),
   .atOffset 0x160b (.cmp_r64_imm8 0x48 0xff 0xec (by decide) rfl rfl),
   .atOffset 0x1615 (.cmp_r64_imm8 0x48 0xff 0xef (by decide) rfl rfl),
   .atOffset 0x1628 (.cmp_r64_imm8 0x48 0xff 0xfa (by decide) rfl rfl),
   .atOffset 0x1632 (.cmp_r64_imm8 0x48 0xff 0xfb (by decide) rfl rfl),
   .atOffset 0x163c (.cmp_r64_imm8 0x48 0xff 0xff (by decide) rfl rfl),
   .atOffset 0x1646 (.cmp_r64_imm8 0x48 0xff 0xfe (by decide) rfl rfl),
   .atOffset 0x1659 (.cmp_r64_imm8 0x48 0xff 0xdf (by decide) rfl rfl),
   .atOffset 0x165f (.cmp_r64_imm8 0x48 0xff 0xd9 (by decide) rfl rfl),
   .atOffset 0x1665 (.cmp_r64_imm8 0x48 0xff 0xda (by decide) rfl rfl),
   .atOffset 0x1678 (.cmp_r64_imm8 0x48 0xff 0xe0 (by decide) rfl rfl),
   .atOffset 0x167e (.cmp_r64_imm8 0x48 0xff 0xe4 (by decide) rfl rfl),
   .atOffset 0x1691 (.cmp_r64_imm8 0x48 0xff 0xe8 (by decide) rfl rfl),
   .atOffset 0x1697 (.cmp_r64_imm8 0x48 0xff 0xea (by decide) rfl rfl),
   .atOffset 0x16aa (.cmp_r64_imm8 0x48 0xff 0xf2 (by decide) rfl rfl),
   .atOffset 0x16b0 (.cmp_r64_imm8 0x48 0xff 0xf3 (by decide) rfl rfl),
   .atOffset 0x16c3 (.cmp_r64_imm8 0x48 0xff 0xf7 (by decide) rfl rfl),
   .atOffset 0x16c9 (.cmp_r64_imm8 0x48 0xff 0xf8 (by decide) rfl rfl),
   .atOffset 0x178f (.cmp_r64_imm32 0x49 0xfd 0xff (by decide) rfl rfl),
   .atOffset 0x17ed (.cmp_r64_imm8 0x49 0xfd 0x7 (by decide) rfl rfl),
   .atOffset 0x180f (.cmp_r64_r64 0x4d 0xe5 (by decide) rfl),
   .atOffset 0x1834 (.cmp_r64_imm8 0x48 0xf8 0xef (by decide) rfl rfl)]

def aluRegCmpFrom0ffd : List Nat := aluRegCmpFrom0ffdRows.map AluRow.offset

theorem aluRegCmpFrom0ffd_cert (i : Nat) (h : i ∈ aluRegCmpFrom0ffd) : CertAt i := by
  have checked : aluRegCmpFrom0ffdRows.all AluRow.check = true := by kernel_rfl
  exact AluRow.cert checked h

end JobChannel.HTTPS.Agent.ProcessTools.Certified
