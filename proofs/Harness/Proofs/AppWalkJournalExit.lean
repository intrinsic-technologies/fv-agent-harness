import Harness.Proofs.AppWalkExit
import Harness.Proofs.Guarantees.AuthorizeQuiet
import Harness.Spec.Agent.Pipes

set_option autoImplicit false
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.AppWalk
open _root_.Harness.Spec.Headline
open _root_.Harness.Proofs.ServiceObservable (JournalQuiet)
open JobChannel.Gate JobChannel.CoreTransfer
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

def JournalExit : Prop :=
  ∀ {r : KernelRun} {k n t : Nat} {s : Slot.CPU},
    Horizon r k t → ViewAt r k t → Dispatches r k t → k+n ≤ t →
    Boundary r (k+n) s → Http.Cpu.At s 0x1b → gpr s 0 = 25 →
    JournalQuiet r (k+n) t ∧ Pipes.sent r k (t-k) .reply = Pipes.sent r k n .reply

end JobChannel.HTTPS.Agent.ServiceElf.Transport.AppWalk
