import Harness.Proofs.HybridTranslate

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.Low.Hybrid

open X86.Machine Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.PageTable Kernel.Spec.Elf

variable {slot : Fin 16} {m : Ram} {va n : Nat} {pa : BitVec 64} {w : Bool}

theorem huge_limits (h : hugeVa slot va) : 2^33 ≤ va ∧ va < 40 * 2^30 := by
  have := huge_index.mp h
  have cap := hugePages_le slot
  unfold hugePageSize hugeVaBase at this
  omega

end JobChannel.HTTPS.Agent.Low.Hybrid
