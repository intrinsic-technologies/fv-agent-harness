import Harness.Proofs.Guarantees.AuthorizeBootSpec
import Harness.Proofs.HighMainBootJournalSpec

set_option autoImplicit false

namespace Harness.Proofs.ServiceObservable.OnlineHistory

open JobChannel.HTTPS.Agent JobChannel.HTTPS.Agent.ServiceElf
open JobChannel.HTTPS.Agent.ServiceElf.Transport
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

def StartAtCuts : Prop :=
  ∀ {r : KernelRun} {k n : Nat}, HighMain.Run r k (k+n) →
    HighMain.StartupCut r k (k+n) ∨
      ∃ m root u began, m ≤ n ∧
        HighMain.StartupLinked k r k m (k+n) u ∧
        AppWalk.Resting r k {} u ∧ Code.Supplies root ∧ Decode.Loaded root.external ∧
        Code.Header root u (Main.bootKey r k) (Main.start began) ∧
        Code.Prefix .requestHead u []

end Harness.Proofs.ServiceObservable.OnlineHistory
