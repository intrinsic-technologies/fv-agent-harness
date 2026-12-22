import Harness.Proofs.ProcessAppSendPath
import Harness.Proofs.ProcessServiceCallsStages

set_option autoImplicit false
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.AppSend
open _root_.Harness.Proofs.ProcessScrub (Regular AtCall)
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

def RegularStep : Prop :=
  ∀ {r : KernelRun} {k i t : Nat} {s u : Slot.CPU},
    ServiceTrace.Run r k t → k ≤ i → i ≤ t → Boundary r i s → ServiceStep s u →
    s.RIP.toNat < 0x100004c6e → ProtectedWrite s u → ProtectedTarget u →
    (∀ {j}, Boundary r j s → Boundary r (j+1) u → TlsEntrySp.Observation r j) →
    ServiceTrace.Through (Regular r k t) (fun j => ¬ AtCall r j) i t fun m =>
      ∃ j, i ≤ j ∧ j+1 = m ∧ Boundary r j s ∧ Boundary r m u

def RegularPath : Prop :=
  ∀ {r : KernelRun} {k i t : Nat} {s u : Slot.CPU},
    ServiceTrace.Run r k t → k ≤ i → i ≤ t → Boundary r i s →
    s.RIP.toNat < 0x100004c6e → Unchanged s u →
    ServiceTrace.Through (Regular r k t) (fun j => ¬ AtCall r j) i t fun m =>
      Boundary r m u

end JobChannel.HTTPS.Agent.ServiceElf.Transport.AppSend
