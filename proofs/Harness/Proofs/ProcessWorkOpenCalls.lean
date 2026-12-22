import Harness.Proofs.ProcessWorkOpenClosedSpec

set_option autoImplicit false

namespace Harness.Proofs.ProcessWorkspace
open JobChannel.HTTPS.Agent Harness.Spec.Runtime
open Kernel.Spec.Platform Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView

def ScratchCalls (r : KernelRun) (k n : Nat) : Prop :=
  ∀ j, k ≤ j → j < k+n → Call large r.state 1 j → nr r.state j ∈ [4,27] →
    AllocationVacancy r k (j-k) →
    ∀ h, k ≤ h → h < j → Call large r.state 1 h →
      nr r.state h ∉ [23,25,28,29] ∧
      (nr r.state h = 5 → 2 ≤ (r.state h).cpu.GPR[7].toNat) ∧
      (nr r.state h = 27 → (r.state h).cpu.GPR[6].toNat = 0)

def DescriptorResume (r : KernelRun) (k n : Nat) : Prop :=
  ∀ j t l, k ≤ j → t < l → l ≤ k+n → Call large r.state 1 j → nr r.state j ∈ [4,5] →
    Files.Applied r.state j t → Next r.state 1 j l → ∀ d : Fin 32,
      ramReadU16 (r.state l).cpu.external (Transport.fdAddr link 1 d) =
      ramReadU16 (r.state t).cpu.external (Transport.fdAddr link 1 d)

end Harness.Proofs.ProcessWorkspace
