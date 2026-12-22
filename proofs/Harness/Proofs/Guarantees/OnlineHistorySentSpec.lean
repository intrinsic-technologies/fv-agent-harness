import Harness.Proofs.ProcessCoreEvents
import Harness.Proofs.PipeTransferJournal

set_option autoImplicit false

namespace Harness.Proofs.ServiceObservable.OnlineHistory

open Harness.Spec.Runtime Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open JobChannel.HTTPS.Agent

def SentQuiet : Prop :=
  ∀ {r : KernelRun} {k n i l : Nat} {who : Attribution},
    JobChannel.HTTPS.Agent.Kernel → r.Covered (k+n) → PipeHistory who large r.state k (k+n) →
    i ≤ l → l ≤ n → User r.state (k+i) 0 →
    (∀ j, k+i ≤ j → j < k+l → Call large r.state 0 j → nr r.state j ≠ 1 ∧ nr r.state j ≠ 3) →
      Pipes.sent r k l .reply = Pipes.sent r k i .reply

end Harness.Proofs.ServiceObservable.OnlineHistory
