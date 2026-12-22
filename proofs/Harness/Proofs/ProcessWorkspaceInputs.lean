import Harness.Proofs.ProcessWorkspaceSpec

set_option autoImplicit false

namespace Harness.Proofs.ProcessWorkspace
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open Harness.Spec.Headline Harness.Spec.Headline.ToolIO Harness.Spec.Runtime
open JobChannel.HTTPS.Agent

def ParentNetwork (r : KernelRun) (k n : Nat) : Prop :=
  ∀ j, k ≤ j → j < k+n → Call large r.state 1 j → NoNetwork (r.state j) 1

def AfterStart (P : KernelRun → Nat → Nat → Prop) : Prop :=
  ∀ (r : KernelRun) (ed : JobChannel.Controller.Edition), PinnedRun r ed →
    ∀ k n, FirstUser r.state k → r.Covered (k+n) → P r k n

end Harness.Proofs.ProcessWorkspace
