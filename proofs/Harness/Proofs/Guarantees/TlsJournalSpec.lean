import Harness.Proofs.Guarantees.AuthorizeQuiet
import Harness.Proofs.ProcessTransportCursorLibrary

set_option autoImplicit false

namespace Harness.Proofs.ServiceObservable

open Harness.Spec.Headline Harness.Spec.ServiceSlot
open Harness.Spec.ServiceSecurity (slotCpu)
open JobChannel.HTTPS.Agent (KernelRun)
open JobChannel.HTTPS.Agent.ServiceElf.Transport (InLibrary CallbackSite)
open Kernel.Spec.Machine (stackTop)
open scoped JobChannel.Startup.Virtual

def TlsPending (r : KernelRun) (i j : Nat) : Prop :=
  ∀ u, i < u → u ≤ j → serviceUser r u = true →
    ¬ mbedReturn (slotCpu r (i+1)) (slotCpu r u)

structure TlsResumed (r : KernelRun) (i j : Nat) : Prop where
  later : i < j
  pending : TlsPending r i j
  quiet : JournalQuiet r (i+1) j
  before : serviceUser r j = true
  after : serviceUser r (j+1) = true
  back : mbedReturn (slotCpu r (i+1)) (slotCpu r (j+1))
  arrival : ∀ off, stackTop (slotCpu r (i+1)) = pcAt off → serviceArrival r j off = true

def TlsJournal : Prop :=
  ∀ {r : KernelRun} {ed : JobChannel.Controller.Edition} {k i t : Nat} {f : SecureForeign},
    PinnedRun r ed → r.Covered t → TlsLibraryContractAt r t →
    InLibrary r k i (i+1) f → ¬ CallbackSite (stackTop (slotCpu r (i+1))) → i < t →
      (TlsPending r i t ∧ JournalQuiet r (i+1) t) ∨
        ∃ j, j < t ∧ TlsResumed r i j

end Harness.Proofs.ServiceObservable
