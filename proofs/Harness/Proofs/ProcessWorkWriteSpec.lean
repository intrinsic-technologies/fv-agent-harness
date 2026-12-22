import Harness.Proofs.ProcessWorkspaceSpec

set_option autoImplicit false

namespace Harness.Proofs.ProcessWorkWrite

open Harness.Spec.Headline JobChannel.HTTPS.Agent

def WriteCommand (r : KernelRun) (k n : Nat) : Prop :=
  ProcessWorkspace.Command r k n .writeFile

end Harness.Proofs.ProcessWorkWrite
