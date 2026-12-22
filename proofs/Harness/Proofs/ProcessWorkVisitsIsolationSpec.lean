import Harness.Spec.Tools.Observable
import Harness.Proofs.FamilyChoice

set_option autoImplicit false

namespace Harness.Proofs.ProcessWorkspace
open JobChannel.HTTPS.Agent Harness.Spec.Runtime
open Kernel.Spec.Guarantees.ProcessView (Call Endpoint)

def ScratchIsolated (r : KernelRun) (k n : Nat) : Prop :=
  ∀ j, k ≤ j → j < k+n → Call large r.state 1 j → (r.state j).cpu.GPR[7].toNat = 2 →
    ¬ Endpoint r.state 1 j (Pipes.index .command) false ∧
    ¬ Endpoint r.state 1 j (Pipes.index .result) true

end Harness.Proofs.ProcessWorkspace
