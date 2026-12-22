import Harness.Proofs.ProcessTransportHighSysSpec
import Harness.Proofs.Guarantees.OnlineHistoryTakenSpec

set_option autoImplicit false

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighSys
open Kernel.Spec.Guarantees Kernel.Spec.PacketFilter
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open _root_.Harness.Proofs.ServiceObservable.OnlineHistory
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

def LinkedCases : Prop :=
  ∀ {r : KernelRun} {k n t : Nat} {cfg : FilterConfig} {z : Socket}
    {p : Code.Port} {s : Slot.CPU},
    Horizon r k t → FirstUser r.state k → ViewAt r k t →
    History r k (k+n) → Linked r k n t cfg z s → Request p s →
      (WireFromTls r t ∧ Stopped r (k+n) t s) ∨ ∃ m b bs, n < m ∧ Linked r k m t cfg z b ∧
        NoSend r (k+n) (k+m) ∧ Returned r k (k+n) t (k+m) p s b bs

def ReadTaken : Prop :=
  ∀ {r : KernelRun} {k n i m : Nat} {p : Code.Port} {s b : Slot.CPU} {bs : Bytes},
    Horizon r k (k+n) → FirstUser r.state k → ViewAt r k (k+n) →
    ProcessView.User r.state (k+i) 0 → Request p s → p.fd = 0 → Returned r k (k+i) (k+n) (k+m) p s b bs →
      Pipes.taken r k m .request = Pipes.taken r k i .request ++ bs

def ReadTakenFromJournal : Prop := TakenQuiet → TakenRead → TakenEmpty → ReadTaken

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighSys
