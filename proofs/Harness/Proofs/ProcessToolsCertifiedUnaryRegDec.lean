import Harness.Proofs.ProcessToolsCertifiedAluRegCmpFrom007d

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384

namespace JobChannel.HTTPS.Agent.ProcessTools.Certified
open Harness.Proofs.ProcessSlotTransport

private def unaryRegDecRows : List AluRow :=
  [.atOffset 0x3cd (.dec_r32_rex 0x41 0xc9 (by decide) rfl rfl),
   .atOffset 0x53c (.dec_r32_rex 0x41 0xcb (by decide) rfl rfl),
   .atOffset 0x5e2 (.dec_r64 0x49 0xca (by decide) rfl rfl),
   .atOffset 0x5fb (.dec_r64 0x49 0xca (by decide) rfl rfl),
   .atOffset 0x85b (.dec_r64 0x48 0xc8 (by decide) rfl rfl),
   .atOffset 0x9ef (.dec_r64 0x48 0xc9 (by decide) rfl rfl),
   .atOffset 0x12c1 (.dec_r64 0x48 0xc9 (by decide) rfl rfl),
   .atOffset 0x137e (.dec_r64 0x49 0xc8 (by decide) rfl rfl),
   .atOffset 0x147b (.dec_r64 0x49 0xc9 (by decide) rfl rfl)]

def unaryRegDec : List Nat := unaryRegDecRows.map AluRow.offset

theorem unaryRegDec_cert (i : Nat) (h : i ∈ unaryRegDec) : CertAt i := by
  have checked : unaryRegDecRows.all AluRow.check = true := by kernel_rfl
  exact AluRow.cert checked h

end JobChannel.HTTPS.Agent.ProcessTools.Certified
