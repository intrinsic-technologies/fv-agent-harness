import Harness.Proofs.ProcessDisclosureCapture

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 4096
set_option maxHeartbeats 500000
namespace Harness.Proofs.ProcessDisclosure.Capture
open Harness.Spec.Headline Harness.Spec.Headline.ResultIO
open Kernel.Spec.Guarantees
open JobChannel.HTTPS.Agent

def PrefixReads (r : KernelRun) (k n : Nat) : Prop :=
  ∀ row first fork shut previous e, Visits r k n (first :: fork :: shut :: (previous ++ [e])) →
    PipeCall r first → FreePair r first.issue → Created r first row →
    FileCall r k fork (.fork 0) → shut.nr r = 5 → shut.fd r = 3 →
    Pump r previous → Reading r e → PipeRead r row e

end Harness.Proofs.ProcessDisclosure.Capture
