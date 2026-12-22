import Harness.Proofs.ProcessTransportHighSysSpec
import Harness.Proofs.Guarantees.AuthorizeQuiet

set_option autoImplicit false

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighSys
open _root_.Harness.Proofs.ServiceObservable (JournalQuiet)
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

def StoppedQuiet : Prop :=
  ∀ {r : KernelRun} {k start t : Nat} {p : Code.Port} {s : Slot.CPU},
    Stopped r start t s → Horizon r k t → Request p s → JournalQuiet r start t

def ReturnedQuiet : Prop :=
  ∀ {r : KernelRun} {k start t l : Nat} {p : Code.Port} {s b : Slot.CPU} {bs : Bytes},
    Returned r k start t l p s b bs → Horizon r k t → Request p s → JournalQuiet r start l

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighSys
