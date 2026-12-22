import Harness.Proofs.ProcessServiceCallsStages
import Harness.Proofs.HighMainRejectEraseSpec

set_option autoImplicit false
namespace Harness.Proofs.ProcessScrub
open Harness.Spec.Headline Harness.Spec.ServiceSlot
open JobChannel.HTTPS.Agent JobChannel.HTTPS.Agent.ServiceElf
open JobChannel.HTTPS.Agent.ServiceElf.Transport
open Kernel.Spec.Machine
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

def AccessThrough : Prop :=
  ∀ {r : KernelRun} {k t i : Nat} {s u v : Slot.CPU},
    ServiceTrace.Run r k t → ServiceTrace.Visit r k t i s →
    (∃ a, k ≤ a ∧ a < i ∧ serviceArrival r a ServiceSite.pageConsumed = true) →
    CertStep s u → ProtectedWrite s u →
    u.RIP = pcAt ServiceSite.erase → gpr u 7 = access →
    HighMain.EraseWalk access accessSize u v → Scratch v →
    (∀ {j}, Boundary r (j+1) v → TlsEntrySp.Observation r j) →
    ServiceTrace.Stage r k t i fun l =>
      ServiceTrace.Visit r k t l v ∧
        ∃ a, k ≤ a ∧ a < l ∧ serviceArrival r a ServiceSite.pageConsumed = true

end Harness.Proofs.ProcessScrub
