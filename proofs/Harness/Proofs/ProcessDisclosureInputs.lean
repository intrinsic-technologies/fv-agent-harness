import Harness.Proofs.ProcessDisclosureCapture
import Harness.Proofs.ProcessDisclosureRead

set_option autoImplicit false
namespace Harness.Proofs.ProcessDisclosure.Capture
open Harness.Spec.Headline Harness.Spec.Headline.ResultIO
open Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.ProcessView (Away BytesAt pid)
open JobChannel.Harness JobChannel.HTTPS.Agent
open JobChannel.Controller (Edition)

def Allocate (r : KernelRun) (k n : Nat) : Prop :=
  ∀ first, Visit r k n first → PipeCall r first →
    FreePair r first.issue → ∃ row, Created r first row

def Retain (r : KernelRun) (k n : Nat) : Prop :=
  ∀ row first fork shut reads close, Window r k n row first fork shut reads close →
    Endpoints r row shut reads close

def AtCuts (P : KernelRun → Nat → Nat → Prop) : Prop :=
  ∀ (r : KernelRun) (ed : Edition), PinnedRun r ed → ∀ t, r.Covered t →
    P r (userStart r t) (t - userStart r t)

end Harness.Proofs.ProcessDisclosure.Capture
