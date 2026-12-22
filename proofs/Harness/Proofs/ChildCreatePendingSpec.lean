import Harness.Proofs.ChildCreateRetainSpec

set_option autoImplicit false
namespace Harness.Proofs.ProcessDisclosure.Capture
open Harness.Spec.Headline Harness.Spec.Headline.ResultIO
open Kernel.Spec.Guarantees
open JobChannel.HTTPS.Agent

def PendingRetention (r : KernelRun) (k n : Nat) : Prop :=
  ∀ first row j (write : Bool), Visit r k n first → PipeCall r first → FreePair r first.issue →
    Created r first row → j ≤ k+n → ProcessView.User r.state j 1 → first.resume ≤ j →
    let fd := if write then 3 else 2
    (∀ h, first.resume ≤ h → h < j →
      Transport.entered Harness.Spec.Runtime.large r.state h 1 → KeepsSlot r fd h) →
    PipeEnd r j 1 fd row write

theorem PendingRetention.slots {r : KernelRun} {k n : Nat} (h : PendingRetention r k n) :
    SlotRetention r k n :=
  fun first row e write visit pipe free made atE => h first row e.issue write visit pipe
    free made (Nat.le_trans (Nat.le_of_lt atE.2.2.1.order) atE.2.2.2) atE.2.2.1.start

end Harness.Proofs.ProcessDisclosure.Capture
