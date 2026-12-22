import Harness.Proofs.ProcessDisclosureInputs

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 400000
set_option backward.isDefEq.lazyWhnfCore true
namespace Harness.Proofs.ProcessDisclosure.Capture
open Harness.Spec.Headline Harness.Spec.Headline.ResultIO
open Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.ProcessView (pid)
open JobChannel.HTTPS.Agent

attribute [local irreducible] Harness.Spec.Runtime.Run.state

def InitialCall (r : KernelRun) (birth : Nat) (q : Fin 16) (j : Nat) : Prop :=
  birth < j ∧ pid r.state birth q = pid r.state j q ∧
    Transport.entered Harness.Spec.Runtime.large r.state j q ∧
    ∀ h, birth < h → h < j → ¬ Transport.entered Harness.Spec.Runtime.large r.state h q

end Harness.Proofs.ProcessDisclosure.Capture
