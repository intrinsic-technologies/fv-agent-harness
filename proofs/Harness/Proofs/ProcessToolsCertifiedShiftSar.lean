import Harness.Proofs.ProcessToolsCertifiedAluRegAnd

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384

namespace JobChannel.HTTPS.Agent.ProcessTools.Certified
open Harness.Proofs.ProcessSlotTransport

private def shiftSarRows : List LogicRow :=
  [.noFlags 0x12cd [0x49, 0xc1, 0xf8, 0x20]
     (fun _ => ⟨_, .sar_r64_imm8 0x49 0xf8 0x20 (by decide) rfl rfl⟩),
   .noFlags 0x138d [0x49, 0xc1, 0xf9, 0x20]
     (fun _ => ⟨_, .sar_r64_imm8 0x49 0xf9 0x20 (by decide) rfl rfl⟩),
   .noFlags 0x148a [0x49, 0xc1, 0xfa, 0x20]
     (fun _ => ⟨_, .sar_r64_imm8 0x49 0xfa 0x20 (by decide) rfl rfl⟩)]

def shiftSar : List Nat := shiftSarRows.map LogicRow.offset

theorem shiftSar_cert (i : Nat) (h : i ∈ shiftSar) : CertAt i := by
  have checked : shiftSarRows.all LogicRow.check = true := by kernel_rfl
  exact LogicRow.cert checked h

end JobChannel.HTTPS.Agent.ProcessTools.Certified
