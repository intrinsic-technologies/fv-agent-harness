import Harness.Proofs.ProcessResultsCommand

set_option autoImplicit false

namespace JobChannel.HTTPS.Agent.ProcessResults.ListDir
open Harness.Spec.Headline Harness.Spec.Runtime

def Result (r : KernelRun) (k n : Nat) : Prop :=
  Command r k n .listDir

end JobChannel.HTTPS.Agent.ProcessResults.ListDir
