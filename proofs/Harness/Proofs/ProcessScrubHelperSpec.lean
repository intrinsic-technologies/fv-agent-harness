import Harness.Proofs.ProcessScrubPhysicalSpec
import Harness.Proofs.Guarantees.TlsJournalCallbackSpec
import Harness.Proofs.ProcessServiceCallsOutput
import Harness.Proofs.ProcessServiceCallsPost

set_option autoImplicit false
namespace Harness.Proofs.ProcessScrub
open Harness.Spec.Headline Harness.Spec.ServiceSlot
open JobChannel.HTTPS.Agent JobChannel.HTTPS.Agent.ServiceElf
open JobChannel.HTTPS.Agent.ServiceElf.Transport
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

def HelperStep (r : KernelRun) (k t j : Nat) : Prop :=
  Regular r k t j ∧ PostCalls r j (j+1) ∧ ServiceTrace.Issue r j ∧
    (serviceUser r j = true → CallbackSite (r.state j).cpu.RIP ∧
      (r.state j).cpu.RIP.toNat < 0x100004c6e)

theorem HelperStep.region {r : KernelRun} {k t j : Nat} (h : HelperStep r k t j)
    (user : serviceUser r j = true) : CallbackSite (r.state j).cpu.RIP :=
  (h.2.2.2 user).1

theorem HelperStep.below {r : KernelRun} {k t j : Nat} (h : HelperStep r k t j)
    (user : serviceUser r j = true) : (r.state j).cpu.RIP.toNat < 0x100004c6e :=
  (h.2.2.2 user).2

structure HelperCut (r : KernelRun) (j : Nat) : Prop where
  quiet : ¬ AtCall r j
  tls : ServiceObservable.TlsHelperCut r j
  below : serviceUser r j = true → (r.state j).cpu.RIP.toNat < 0x100004c6e

def HelperThrough : Prop :=
  ∀ {r : KernelRun} {k i t : Nat} {s u : Slot.CPU},
    Horizon r k t → ViewAt r k t → ExecutesForms r t → ProtectedWalk s u →
    s.RIP ≠ pcAt ServiceSite.post → k ≤ i → i ≤ t → Boundary r i s →
    (∀ {j}, Boundary r (j+1) u → TlsEntrySp.Observation r j) →
      ServiceTrace.Through (HelperStep r k t) (HelperCut r) i t
        fun l => Boundary r l u

end Harness.Proofs.ProcessScrub
