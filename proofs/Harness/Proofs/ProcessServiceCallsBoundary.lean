import Harness.Proofs.ProcessServiceCallsTrace
import Harness.Proofs.ProcessTransportCursorClock
import Harness.Proofs.ProcessServiceCallsOutput

set_option autoImplicit false

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.ServiceTrace
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open _root_.Harness.Proofs.ProcessSlotTransport (CodeAt)
open _root_.Harness.Spec.Headline
open JobChannel.Controller (Edition)
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

def Observed (r : KernelRun) (i t : Nat) (a : Slot.CPU) (Q : Nat → Nat → Prop) : Prop :=
  Through (Retry r a) (fun j => User r.state j 0 → Boundary r j a) i t fun j =>
    j < t ∧ Boundary r j a ∧ Entered r j t a ∧
      (Away r.state 0 j (t+1) ∨ ∃ l, l ≤ t ∧ Resumed r j l ∧ Q j l)

def Dispatch : Prop :=
  ∀ {r : KernelRun} {k i t : Nat} {a : Slot.CPU},
    Horizon r k t → ViewAt r k t → Dispatches r k t → CodeAt a [15, 5] →
    k ≤ i → i ≤ t → Boundary r i a → Observed r i t a fun _ _ => True

end JobChannel.HTTPS.Agent.ServiceElf.Transport.ServiceTrace
