import Harness.Proofs.Guarantees.OnlineHistorySpec
import Harness.Proofs.Guarantees.HttpRouteReady
import Harness.Proofs.HighMainSpec

set_option autoImplicit false

namespace Harness.Proofs.ServiceObservable.OnlineHistory

open JobChannel (Bytes)
open JobChannel.HTTPS.Agent JobChannel.HTTPS.Agent.ServiceElf
open JobChannel.HTTPS.Agent.ServiceElf.Transport

def PhysicalBoot : Prop :=
  ∀ {r : KernelRun} {k n : Nat} {key : Bytes},
    HighMain.Run r k (k+n) → Main.bootKey r k = some key →
      Boot r k n key (HttpRoute.Ready r k n)

end Harness.Proofs.ServiceObservable.OnlineHistory
