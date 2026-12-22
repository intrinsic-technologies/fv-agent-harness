import Harness.Proofs.ProcessTransportHighSysSpec
import Harness.Proofs.Guarantees.OnlineHistorySentSpec

set_option autoImplicit false

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighSys
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open _root_.Harness.Proofs.ServiceObservable.OnlineHistory
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

def ReadSent : Prop :=
  ∀ {r : KernelRun} {k n i m : Nat} {p : Code.Port} {s : Slot.CPU},
    Horizon r k (k+n) → ViewAt r k (k+n) → User r.state (k+i) 0 → i ≤ m → m ≤ n →
    Request p s → p.fd = 0 →
    (Stopped r (k+i) (k+m) s ∨ ∃ b bs, Returned r k (k+i) (k+n) (k+m) p s b bs) →
      Pipes.sent r k m .reply = Pipes.sent r k i .reply

def ReadSentFromJournal : Prop := SentQuiet → ReadSent

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighSys
