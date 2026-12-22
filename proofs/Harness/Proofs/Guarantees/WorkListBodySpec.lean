import Harness.Proofs.ProcessToolsGuardSession

set_option autoImplicit false

namespace JobChannel.HTTPS.Agent.ProcessResults.ListDir

def Visits (r : KernelRun) (k n : Nat) : Prop :=
  ProcessTools.GuardedBody r k n .listDir

end JobChannel.HTTPS.Agent.ProcessResults.ListDir
