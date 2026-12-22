import Harness.Proofs.ProcessWorkRunSpec

set_option autoImplicit false

namespace Harness.Proofs.ProcessWorkRun
open Harness.Spec.Headline.ToolIO JobChannel.HTTPS.Agent

def ChildCalls (r : KernelRun) (k n : Nat) : Prop :=
  ∀ {j p}, (j,p) ∈ fileCalls r k n → p ≠ 1 →
    ∃ i f a, Accepted r k j i f a ∧ a.tool = .run

end Harness.Proofs.ProcessWorkRun
