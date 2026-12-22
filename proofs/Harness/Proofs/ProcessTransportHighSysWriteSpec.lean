import Harness.Proofs.ProcessTransportHighSysSpec
import Harness.Proofs.Guarantees.OnlineHistoryTakenSpec

set_option autoImplicit false

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighSys
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open _root_.Harness.Proofs.ServiceObservable.OnlineHistory
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

def WriteQuiet : Prop :=
  ∀ {r : KernelRun} {start j stop : Nat} {p : Code.Port} {s : Slot.CPU},
    Request p s → p.fd = 1 → Retries r start j s → Away r.state 0 j stop →
    ∀ i, start ≤ i → i < stop → Call _root_.Harness.Spec.Runtime.large r.state 0 i →
      nr r.state i ≠ 0 ∧ nr r.state i ≠ 2

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighSys
