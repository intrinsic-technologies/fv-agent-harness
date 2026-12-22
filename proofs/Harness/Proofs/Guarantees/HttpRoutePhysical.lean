import Harness.Proofs.Guarantees.HttpRouteReady
import Harness.Proofs.Guarantees.HttpRouteSpec
import Harness.Proofs.Guarantees.HttpRouteRun
import Harness.Proofs.HighMainSpec

set_option autoImplicit false
namespace Harness.Proofs.ServiceObservable.OnlineHistory

open JobChannel (Bytes)
open JobChannel.HTTPS.Agent JobChannel.HTTPS.Agent.ServiceElf
open JobChannel.HTTPS.Agent.ServiceElf.Transport

def PhysicalPost : Prop :=
  ∀ {r : KernelRun} {k n : Nat} {key : Bytes},
    HighMain.Run r k (k+n) → Main.bootKey r k = some key →
      HttpRoute.Post r k n key (HttpRoute.Ready r k n)

def PhysicalRun : Prop :=
  ∀ {r : KernelRun} {k n : Nat} {key : Bytes},
    HighMain.Run r k (k+n) → Main.bootKey r k = some key → HttpRoute.Run r k n key

end Harness.Proofs.ServiceObservable.OnlineHistory
