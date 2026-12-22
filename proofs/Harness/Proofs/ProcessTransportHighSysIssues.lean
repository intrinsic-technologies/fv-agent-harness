import Harness.Proofs.ProcessTransportHighSysSpec
import Harness.Proofs.ProcessServiceCallsOutput
import Harness.Proofs.ProcessServiceCallsTrace
import Harness.Proofs.ProcessTransportHighSysPipe

set_option autoImplicit false
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighSys

open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

theorem Request.issue {r : KernelRun} {j : Nat} {p : Code.Port} {s : Slot.CPU}
    (req : Request p s) (dest : ServiceTrace.Destinations s) (here : Boundary r j s) :
    ServiceTrace.Issue r j := by
  intro _
  refine ⟨?_,s,here,dest⟩
  rw [req.numberAt here]
  cases p <;> decide

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighSys
