import Harness.Proofs.ProcessCoreEvents
import Harness.Proofs.PipeTransferJournal

set_option autoImplicit false

namespace Harness.Proofs.ServiceObservable.OnlineHistory

open Harness.Spec.Runtime Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open JobChannel.HTTPS.Agent
open JobChannel (Bytes)

def TakenQuiet : Prop :=
  ∀ {r : KernelRun} {k n i l : Nat} {who : Attribution},
    JobChannel.HTTPS.Agent.Kernel → r.Covered (k+n) → PipeHistory who large r.state k (k+n) →
    i ≤ l → l ≤ n → User r.state (k+i) 0 →
    (∀ j, k+i ≤ j → j < k+l → Call large r.state 0 j → nr r.state j ≠ 0 ∧ nr r.state j ≠ 2) →
      Pipes.taken r k l .request = Pipes.taken r k i .request

def TakenRead : Prop :=
  ∀ {r : KernelRun} {k n j l t : Nat} {who : Attribution} {xs : Bytes},
    JobChannel.HTTPS.Agent.Kernel → r.Covered (k+n) → PipeHistory who large r.state k (k+n) →
    Next r.state 0 j l → l ≤ k+n → nr r.state j = 0 →
    j < t → t < l → Commit r.state k t (Pipes.index .request) false xs → who t = (0,j) →
      Pipes.taken r k (l-k) .request = Pipes.taken r k (j-k) .request ++ xs

def TakenEmpty : Prop :=
  ∀ {r : KernelRun} {k n j l : Nat} {who : Attribution},
    JobChannel.HTTPS.Agent.Kernel → r.Covered (k+n) → PipeHistory who large r.state k (k+n) →
    Next r.state 0 j l → l ≤ k+n →
    (∀ t < l, ∀ xs, Commit r.state k t (Pipes.index .request) false xs → who t ≠ (0,j)) →
      Pipes.taken r k (l-k) .request = Pipes.taken r k (j-k) .request

end Harness.Proofs.ServiceObservable.OnlineHistory
