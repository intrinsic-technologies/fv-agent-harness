import Harness.Proofs.ProcessWorkspaceSpec

set_option autoImplicit false
namespace Harness.Proofs.ProcessWorkspace
open Kernel.Spec.Guarantees.ProcessView
open Harness.Spec.Headline.ToolIO Harness.Spec.Runtime
open JobChannel.HTTPS.Agent JobChannel.Harness

def OpenNotRun (r : KernelRun) (k n : Nat) : Prop :=
  ∀ j, k ≤ j → j < k+n → Call large r.state 1 j → nr r.state j = 4 →
    ∀ i f a, rank r k (j,1) = i+1 → (frames r k n)[i]? = some f →
      Tools.prepare f = some a → a.tool ≠ .run

def PipeRun (r : KernelRun) (k n : Nat) : Prop :=
  ∀ j, k ≤ j → j < k+n → Call large r.state 1 j → nr r.state j = 27 →
    ∃ i f a, Accepted r k j i f a ∧ a.tool = .run

end Harness.Proofs.ProcessWorkspace
