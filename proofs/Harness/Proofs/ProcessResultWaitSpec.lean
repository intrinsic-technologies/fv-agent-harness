import Harness.Proofs.ProcessResultPumpSpec

set_option autoImplicit false
namespace JobChannel.HTTPS.Agent.ProcessResults.Run
open Harness.Spec.Runtime

def WaitLoop (r : KernelRun) (k n : Nat) : Prop := Pump r k n → Collect r k n

end JobChannel.HTTPS.Agent.ProcessResults.Run
