import Harness.Proofs.Guarantees.HttpRouteReady
import Harness.Proofs.Guarantees.OnlineHistoryReadSpec
import Harness.Proofs.HighMainReadSpec

set_option autoImplicit false

namespace Harness.Proofs.ServiceObservable.OnlineHistory

open Harness.Spec.Headline
open Harness.Proofs.Headline.Transport (Socket)
open JobChannel (Bytes)
open JobChannel.HTTPS.Agent JobChannel.HTTPS.Agent.ServiceElf
open JobChannel.HTTPS.Agent.ServiceElf.Transport
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

def Ordinary : Prop :=
  ∀ {r : KernelRun} {k n i : Nat} {s u : Slot.CPU} {z : Socket},
    HighMain.Run r k (k+n) →
    JournalLinked (k+i) r k i (k+n) (AppWalk.config r k) z s →
    CertWalk s u → JournalTarget u.RIP →
    tlsAttempts r k n = tlsAttempts r k i ∨
      ∃ j, i ≤ j ∧ JournalLinked (k+j) r k j (k+n) (AppWalk.config r k) z u ∧
        Pipes.taken r k j .request = Pipes.taken r k i .request ∧
        tlsAttempts r k j = tlsAttempts r k i

def PhysicalRead : Prop :=
  ∀ {r : KernelRun} {k n : Nat} {key : Bytes},
    HighMain.Run r k (k+n) → Main.bootKey r k = some key →
    Read r k n key (HttpRoute.Ready r k n)

def PhysicalGate : Prop :=
  ∀ {r : KernelRun} {k n : Nat} {key : Bytes},
    HighMain.Run r k (k+n) → Main.bootKey r k = some key →
    Gate r k n key (HttpRoute.Ready r k n)

def PhysicalHeader : Prop :=
  ∀ {r : KernelRun} {k n : Nat} {key : Bytes},
    HighMain.Run r k (k+n) → Main.bootKey r k = some key →
    Header r k n key (HttpRoute.Ready r k n)

end Harness.Proofs.ServiceObservable.OnlineHistory
