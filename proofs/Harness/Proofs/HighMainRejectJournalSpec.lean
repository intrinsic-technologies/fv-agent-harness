import Harness.Proofs.HighMainRejectSpec
import Harness.Proofs.HighMainWriteJournalSpec

set_option autoImplicit false

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain
open _root_.Harness.Spec.ServiceSlot (pcAt)
open _root_.Harness.Spec.Headline
open _root_.Harness.Proofs.ServiceObservable (JournalQuiet)
open Http.Cpu
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

def JournalCleanup : Prop :=
  ∀ {r : KernelRun} {k n t : Nat} {root s : Slot.CPU} {rc : Nat},
    Run r k t → k+n ≤ t → Boundary r (k+n) s → Code.Cleaning root s rc →
    JournalQuiet r (k+n) t ∧ Pipes.sent r k (t-k) .reply = Pipes.sent r k n .reply

def JournalInvalid : Prop :=
  ∀ {r : KernelRun} {k n t : Nat} {root s : Slot.CPU} {book : History.State},
    Run r k t → k+n ≤ t → Boundary r (k+n) s →
    Code.Context root s (Main.bootKey r k) book → At s 0x4bfd →
    JournalQuiet r (k+n) t ∧ WritePrefix r k n (t-k) Code.Failure.bytes

def FailureArrival (r : KernelRun) (k n t : Nat) : Prop :=
  ∃ e, k+n ≤ e ∧ e < t ∧ (r.state e).cpu.RIP = pcAt ServiceSite.postFailure ∧
    serviceArrival r e ServiceSite.unavailable = true ∧
    Pipes.sent r k (e+1-k) .reply = Pipes.sent r k n .reply

def JournalRejected : Prop :=
  ∀ {r : KernelRun} {k n t : Nat} {root s : Slot.CPU},
    Run r k t → k+n ≤ t → Boundary r (k+n) s →
    Code.Rejected root s (Main.bootKey r k) →
    JournalQuiet r (k+n) t ∧
      (Pipes.sent r k (t-k) .reply = Pipes.sent r k n .reply ∨
        FailureArrival r k n t ∧ WritePrefix r k n (t-k) Code.Failure.bytes)

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain
