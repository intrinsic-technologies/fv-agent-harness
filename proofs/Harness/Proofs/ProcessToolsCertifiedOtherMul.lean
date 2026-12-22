import Harness.Proofs.ProcessToolsCertified
import Harness.Proofs.ProcessSlotMulForms

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384

namespace JobChannel.HTTPS.Agent.ProcessTools.Certified
open X86 X86.Machine X86.Helpers X86Proofs
open ToolsTrace
open Harness.Proofs.ProcessSlotTransport

def otherMul : List Nat := [0x12a3, 0x1363, 0x1463]

private theorem mulSite {i : Nat} (m : UInt8)
    (mode : modrmMod m = 3) (group : modrmReg m = 4)
    (raw : rawAt i = [0x49, 0xf7, m]) (empty : liveOut i = 0) : CertAt i := by
  apply CertAt.of (forms := mulRegForm) mulRegTransport
  intro _ _ _ _
  rw [raw]
  refine ⟨_, ⟨_, .mulR64 0x49 m (by decide) mode group, rfl⟩, ?_⟩
  intro b bit
  rw [empty] at bit
  change (0#64).getLsbD b = true at bit
  rw [BitVec.getLsbD_zero] at bit
  contradiction

theorem otherMul_cert (i : Nat) (h : i ∈ otherMul) : CertAt i := by
  simp only [otherMul, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · exact mulSite 0xe1 rfl rfl (by kernel_rfl) (by kernel_rfl)
  · exact mulSite 0xe2 rfl rfl (by kernel_rfl) (by kernel_rfl)
  · exact mulSite 0xe3 rfl rfl (by kernel_rfl) (by kernel_rfl)

end JobChannel.HTTPS.Agent.ProcessTools.Certified
