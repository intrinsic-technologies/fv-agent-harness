import Harness.Proofs.ProcessWorkOpenCalls

set_option autoImplicit false

namespace Harness.Proofs.ProcessWorkspace
open JobChannel.HTTPS.Agent Harness.Spec.Runtime
open Kernel.Spec.Guarantees.ProcessView

def ScratchClose (r : KernelRun) (k n : Nat) : Prop :=
  ∀ j, k ≤ j → j < k+n → Call large r.state 1 j → nr r.state j ∈ [4,27] →
    AllocationVacancy r k (j-k) →
    ∀ h, k ≤ h → h < j → Call large r.state 1 h →
      nr r.state h = 5 → 2 ≤ (r.state h).cpu.GPR[7].toNat

end Harness.Proofs.ProcessWorkspace
