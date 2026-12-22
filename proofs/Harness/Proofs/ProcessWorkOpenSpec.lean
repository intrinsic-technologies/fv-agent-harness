import Harness.Spec.Tools.Observable
import Harness.Proofs.FamilyChoice

set_option autoImplicit false

namespace Harness.Proofs.ProcessWorkspace

open JobChannel.HTTPS.Agent Harness.Spec.Runtime
open Kernel.Spec.Guarantees.ProcessView

def OpenTwo (r : KernelRun) (k n : Nat) : Prop :=
  ∀ j, k ≤ j → j < k+n → Call large r.state 1 j → (r.state j).cpu.GPR[0] = 4 →
    ∀ t ≤ k+n, Files.Applied r.state j t → (r.state t).cpu.GPR[0].toInt ≥ 0 →
      (r.state t).cpu.GPR[0].toNat = 2

end Harness.Proofs.ProcessWorkspace
