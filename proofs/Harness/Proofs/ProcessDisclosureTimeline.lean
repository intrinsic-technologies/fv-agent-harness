import Harness.Spec.Service.Observable
import Harness.Proofs.FamilyChoice

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
set_option backward.isDefEq.lazyWhnfCore true

namespace Harness.Proofs.ProcessDisclosure
open Harness.Spec.Headline
open JobChannel (Bytes)
open JobChannel.HTTPS.Agent JobChannel.HTTPS.Agent.ServiceElf

def response (x : TlsExchange) := Http.response x.reads.reverse

def entities (xs : List TlsExchange) : List Bytes :=
  xs.filterMap fun x => if response x = [] then none else some (response x)

variable {r : KernelRun} {k n m : Nat}

end Harness.Proofs.ProcessDisclosure
