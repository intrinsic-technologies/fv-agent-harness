import Harness.Proofs.ProcessToolsCertifiedAluRegCmpFrom007d

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384

namespace JobChannel.HTTPS.Agent.ProcessTools.Certified
open Harness.Proofs.ProcessSlotTransport

private def unaryRegIncRows : List AluRow :=
  [.atOffset 0x21b (.inc_r64 0x48 0xc2 (by decide) rfl rfl),
   .atOffset 0x31e (.inc_r64 0x48 0xc1 (by decide) rfl rfl),
   .atOffset 0x3d3 (.inc_r64 0x48 0xc1 (by decide) rfl rfl),
   .atOffset 0x491 (.inc_r64 0x49 0xc4 (by decide) rfl rfl),
   .atOffset 0x545 (.inc_r64 0x49 0xc4 (by decide) rfl rfl),
   .atOffset 0x5f5 (.inc_r64 0x48 0xc6 (by decide) rfl rfl),
   .atOffset 0x634 (.inc_r64 0x48 0xc2 (by decide) rfl rfl),
   .atOffset 0x698 (.inc_r64 0x48 0xc0 (by decide) rfl rfl),
   .atOffset 0x6cd (.inc_r64 0x48 0xc0 (by decide) rfl rfl),
   .atOffset 0x839 (.inc_r64 0x49 0xc6 (by decide) rfl rfl),
   .atOffset 0x858 (.inc_r64 0x49 0xc7 (by decide) rfl rfl),
   .atOffset 0x8bf (.inc_r64 0x49 0xc4 (by decide) rfl rfl),
   .atOffset 0x8ed (.inc_r64 0x49 0xc0 (by decide) rfl rfl),
   .atOffset 0x9e6 (.inc_r64 0x48 0xc1 (by decide) rfl rfl),
   .atOffset 0xa6b (.inc_r64 0x48 0xc1 (by decide) rfl rfl),
   .atOffset 0xa8b (.inc_r64 0x48 0xc1 (by decide) rfl rfl),
   .atOffset 0xb0b (.inc_r64 0x48 0xc1 (by decide) rfl rfl),
   .atOffset 0xbcf (.inc_r64 0x48 0xc6 (by decide) rfl rfl),
   .atOffset 0xc54 (.inc_r64 0x48 0xc2 (by decide) rfl rfl),
   .atOffset 0xd79 (.inc_r64 0x48 0xc6 (by decide) rfl rfl),
   .atOffset 0xdba (.inc_r64 0x48 0xc6 (by decide) rfl rfl),
   .atOffset 0xde9 (.inc_r64 0x48 0xc6 (by decide) rfl rfl),
   .atOffset 0xe4a (.inc_r64 0x48 0xc0 (by decide) rfl rfl),
   .atOffset 0xec3 (.inc_r64 0x48 0xc0 (by decide) rfl rfl),
   .atOffset 0xf08 (.inc_r64 0x48 0xc1 (by decide) rfl rfl),
   .atOffset 0xf34 (.inc_r64 0x48 0xc1 (by decide) rfl rfl),
   .atOffset 0xf5e (.inc_r64 0x48 0xc1 (by decide) rfl rfl),
   .atOffset 0xf9b (.inc_r64 0x48 0xc7 (by decide) rfl rfl),
   .atOffset 0xfa4 (.inc_r64 0x48 0xc6 (by decide) rfl rfl),
   .atOffset 0xfaa (.inc_r64 0x48 0xc7 (by decide) rfl rfl),
   .atOffset 0xffa (.inc_r64 0x48 0xc1 (by decide) rfl rfl),
   .atOffset 0x1179 (.inc_r64 0x48 0xc1 (by decide) rfl rfl),
   .atOffset 0x11f9 (.inc_r64 0x48 0xc1 (by decide) rfl rfl),
   .atOffset 0x1254 (.inc_r64 0x48 0xc2 (by decide) rfl rfl),
   .atOffset 0x1318 (.inc_r64 0x48 0xc2 (by decide) rfl rfl),
   .atOffset 0x13d8 (.inc_r64 0x48 0xc1 (by decide) rfl rfl),
   .atOffset 0x1434 (.inc_r64 0x48 0xc2 (by decide) rfl rfl),
   .atOffset 0x14d9 (.inc_r64 0x48 0xc0 (by decide) rfl rfl),
   .atOffset 0x1594 (.inc_r64 0x48 0xc3 (by decide) rfl rfl),
   .atOffset 0x180c (.inc_r64 0x49 0xc4 (by decide) rfl rfl),
   .atOffset 0x1873 (.inc_r64 0x48 0xc3 (by decide) rfl rfl),
   .atOffset 0x1f79 (.inc_r64 0x48 0xc0 (by decide) rfl rfl)]

def unaryRegInc : List Nat := unaryRegIncRows.map AluRow.offset

theorem unaryRegInc_cert (i : Nat) (h : i ∈ unaryRegInc) : CertAt i := by
  have checked : unaryRegIncRows.all AluRow.check = true := by kernel_rfl
  exact AluRow.cert checked h

end JobChannel.HTTPS.Agent.ProcessTools.Certified
