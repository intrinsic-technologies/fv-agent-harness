import Harness.Proofs.ProcessServiceCallsStages
import Harness.Proofs.Headline.ProcessWireJoinForms
import Harness.Proofs.ProcessSlotService

set_option autoImplicit false

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.ServiceTrace
open Kernel.Spec.Guarantees
open _root_.Harness.Spec.Headline
open _root_.Harness.Proofs.ProcessScrub (Step Cut)
open JobChannel.Controller (Edition)
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

def Assembly : Prop :=
  Boot → Read → Request → Post → Resume → Reply →
    ∀ {r : KernelRun} {k t : Nat} {s : Slot.CPU},
      Run r k t → Slot.ProcessLaunch.ServiceGuest r k s → Boundary r k s →
      During (Step r k t) k t ∧ Cut r k t

def ViewAtTlsCut : Prop :=
  ∀ {r : KernelRun} {ed : Edition} {t : Nat}, PinnedRun r ed → r.Covered t →
    FirstUser r.state (userStart r t) → TlsLibraryContractAt r t → ViewAt r (userStart r t) t

end JobChannel.HTTPS.Agent.ServiceElf.Transport.ServiceTrace
