import Harness.Proofs.ProcessWorkspaceSpec

set_option autoImplicit false
namespace Harness.Proofs.ProcessWorkspace
open Kernel.Spec.Guarantees.ProcessView
open Harness.Spec.Runtime JobChannel.HTTPS.Agent

def BetweenOpens (r : KernelRun) (k n : Nat) : Prop :=
  ∀ h j t, k ≤ h → h < j → j < k+n →
    Call large r.state 1 h → (r.state h).cpu.GPR[0] = 4 →
    Files.Applied r.state h t → t < j → (r.state t).cpu.GPR[0].toInt ≥ 0 →
    Call large r.state 1 j →
    ((r.state j).cpu.GPR[0] = 4 ∨ rank r k (h,1) < rank r k (j,1)) →
    ∃ l, t < l ∧ l < j ∧ Call large r.state 1 l ∧
      (r.state l).cpu.GPR[0] = 5 ∧ (r.state l).cpu.GPR[7] = 2

end Harness.Proofs.ProcessWorkspace
