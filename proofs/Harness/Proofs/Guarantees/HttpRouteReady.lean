import Harness.Proofs.AppWalk
import Harness.Proofs.ProcessTransportCursorJournal

set_option autoImplicit false
namespace Harness.Proofs.ServiceObservable.HttpRoute

open Harness.Spec.Headline
open JobChannel.HTTPS.Agent JobChannel.HTTPS.Agent.ServiceElf
open JobChannel.HTTPS.Agent.ServiceElf.Transport
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

def Ready (r : KernelRun) (k n m : Nat) (s : Slot.CPU) : Prop :=
  ∃ z, JournalLinked (k+m) r k m (k+n) (AppWalk.config r k) z s ∧ AppWalk.Resting r k z s

end Harness.Proofs.ServiceObservable.HttpRoute
