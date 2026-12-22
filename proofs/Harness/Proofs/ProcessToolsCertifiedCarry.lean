import Harness.Proofs.ProcessToolsCertified
import Harness.Proofs.ProcessSlotRegAluSbbTransport

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384

namespace JobChannel.HTTPS.Agent.ProcessTools.Certified
open ToolsTrace
open Harness.Proofs.ProcessSlotTransport

def aluRegSbb : List Nat := [0x354, 0x4c3]

private theorem sbbAt (i : Nat) {bytes : List UInt8} (encoding : RegSbb bytes)
    (raw : rawAt i = bytes) (carry : (liveIn i).getLsbD 0 = true)
    (dead : liveOut i = 0#64) : CertAt i := by
  apply CertAt.of (forms := regSbbForm) regSbbTransport
  intro _ _ _ _
  refine ⟨regAluFlags false (liveIn i).getLsbD,
    ⟨carry, raw.symm ▸ encoding, fun _ h => h.2⟩, ?_⟩
  intro b live
  rw [dead, BitVec.getLsbD_zero] at live
  contradiction

theorem aluRegSbb_354 : CertAt 0x354 :=
  sbbAt 0x354 (.sbb_r32_imm8_rex 0x41 0xd9 0 (by decide) (by decide) (by decide))
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

theorem aluRegSbb_4c3 : CertAt 0x4c3 :=
  sbbAt 0x4c3 (.sbb_r32_imm8_rex 0x41 0xdb 0 (by decide) (by decide) (by decide))
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

theorem aluRegSbb_cert (i : Nat) (h : i ∈ aluRegSbb) : CertAt i := by
  simp only [aluRegSbb, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · exact aluRegSbb_354
  · exact aluRegSbb_4c3

end JobChannel.HTTPS.Agent.ProcessTools.Certified
