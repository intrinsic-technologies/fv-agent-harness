import Harness.Spec.Service.Observable
import Harness.Proofs.ServiceObservableResponse

set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 4096

namespace Harness.Proofs.ServiceObservable

open Harness.Spec.Headline
open JobChannel (Bytes)
open JobChannel.HTTPS.Agent JobChannel.HTTPS.Agent.ServiceElf
open Http.Cpu (PositiveReads AllBlocksUsed)

def readGroups (xs : List TlsExchange) : List (List Bytes) :=
  (xs.filter fun x => !x.reads.isEmpty).map fun x => x.reads.reverse

end Harness.Proofs.ServiceObservable
