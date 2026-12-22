import Harness.Proofs.HighMainSpec
import Harness.Proofs.ProcessTransportCursorJournal

set_option autoImplicit false

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain
open JobChannel.Startup (pcAt)
open _root_.Harness.Spec.Headline
open _root_.Harness.Proofs.ServiceObservable (JournalQuiet)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

def JournalStep : Prop :=
  ∀ {r : KernelRun} {k n t : Nat} {s u : Slot.CPU},
    Run r k t → k+n ≤ t → Boundary r (k+n) s → CertStep s u → JournalTarget u.RIP →
      (JournalQuiet r (k+n) t ∧ PostCalls r (k+n) t) ∨
      ∃ m, n < m ∧ k+m ≤ t ∧ Boundary r (k+m) u ∧
        JournalQuiet r (k+n) (k+m) ∧ PostCalls r (k+n) (k+m) ∧
        (∀ off, u.RIP = pcAt off → serviceArrival r (k+m-1) off = true) ∧
        (r.state (k+m-1)).cpu.RIP = s.RIP

def JournalWalk : Prop :=
  ∀ {r : KernelRun} {k n t : Nat} {s u : Slot.CPU},
    Run r k t → k+n ≤ t → Boundary r (k+n) s → CertWalk s u → JournalTarget u.RIP →
      (JournalQuiet r (k+n) t ∧ PostCalls r (k+n) t) ∨
      ∃ m, n ≤ m ∧ k+m ≤ t ∧ Boundary r (k+m) u ∧
        JournalQuiet r (k+n) (k+m) ∧ PostCalls r (k+n) (k+m) ∧
        (n = m → s = u) ∧
        (n < m → ∀ off, u.RIP = pcAt off → serviceArrival r (k+m-1) off = true)

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain
