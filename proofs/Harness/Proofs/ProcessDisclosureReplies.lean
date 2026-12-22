import Harness.Spec.Headline.Conversation
import Harness.Spec.Service.Observable
import Harness.Spec.Channel.Harness.Prefixes
import Harness.Proofs.FamilyChoice

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 700000
set_option backward.isDefEq.lazyWhnfCore true

namespace Harness.Proofs.ProcessDisclosure
open Harness.Spec.Headline
open JobChannel (Bytes fits replyMax)
open JobChannel.Harness JobChannel.HTTPS JobChannel.HTTPS.Agent
open JobChannel.Controller (Edition owner)

def projected (ed : Edition) (raw : List Bytes) :=
  replyPipe ((raw.filterMap (JobChannel.HTTPS.decode (owner ed).model)).map Answer.body)

variable {r : KernelRun} {k n : Nat} {ed : Edition} {xs : List (Bytes × Bytes)}

end Harness.Proofs.ProcessDisclosure
