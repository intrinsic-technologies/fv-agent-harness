import Harness.Proofs.ProcessToolsCertifiedAluRegCmpFrom007d

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384

namespace JobChannel.HTTPS.Agent.ProcessTools.Certified
open Harness.Proofs.ProcessSlotTransport

private def unaryRegNegRows : List AluRow :=
  [.atOffset 0xce (.neg_r32_rex 0x41 0xd9 (by decide) rfl rfl),
   .atOffset 0x15f (.neg_r32_rex 0x41 0xd9 (by decide) rfl rfl),
   .atOffset 0x863 (.neg_r64 0x49 0xd9 (by decide) rfl rfl),
   .atOffset 0x1444 (.neg_r64 0x48 0xde (by decide) rfl rfl)]

def unaryRegNeg : List Nat := unaryRegNegRows.map AluRow.offset

theorem unaryRegNeg_cert (i : Nat) (h : i ∈ unaryRegNeg) : CertAt i := by
  have checked : unaryRegNegRows.all AluRow.check = true := by kernel_rfl
  exact AluRow.cert checked h

end JobChannel.HTTPS.Agent.ProcessTools.Certified
