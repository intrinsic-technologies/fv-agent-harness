import Harness.Proofs.ProcessWorkspaceSpec

set_option autoImplicit false

namespace Harness.Proofs.ProcessWorkRun

open Harness.Spec.Headline.ToolIO Harness.Proofs.ProcessToolFiles
open JobChannel.HTTPS.Agent Kernel.Spec.Guarantees

def Run (r : KernelRun) (k n : Nat) : Prop :=
  ProcessWorkspace.Command r k n .run ∧ ExecIssues r k (k+n) ∧
    ∀ j p, k ≤ j → j < k+n → Transport.entered Spec.Runtime.large r.state j p →
      ToolsImage r k j p → 3 ≤ p.val → NoNetwork (r.state j) p

end Harness.Proofs.ProcessWorkRun
