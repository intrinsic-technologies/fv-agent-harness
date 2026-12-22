import Harness.Proofs.Headline.ProcessWireJoinSpec
import Harness.Proofs.Headline.ProcessWireJoinSteps
import Harness.Proofs.Guarantees.KernelClauses
import Harness.Proofs.Guarantees.ScheduledCore
import Kernel.Proofs.ClockCall.Physical
import Kernel.Proofs.ProcessBoundary
import Harness.Proofs.ProcessPinned
import Kernel.Proofs.ProcessSwitchScalar
import Kernel.Proofs.ProcessSwitchServiceResume
import Harness.Proofs.ProcessServiceCallsAssemblySpec

set_option autoImplicit false

namespace Harness.Proofs.Headline
open Harness.Spec.Headline
open JobChannel.HTTPS.Agent
open JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.HTTPS.Agent.ServiceElf.Slot.ProcessLaunch (ServiceStartup)
open _root_.Kernel.Spec.Guarantees (Booted)
open _root_.Kernel.Proofs.Direct.ProcessSwitch (AnswerReturns)

theorem wireAtCutsOfView (views : ServiceTrace.ViewAtTlsCut)
    (returns : ∀ {w e sig b}, Booted _root_.Kernel.Proofs.Direct.pin w e b →
      AnswerReturns w e sig b)
    (startup : ServiceStartup) (init : GuestCursor)
    (sites : ServiceForms) (route : ServiceRoute) : WireAtCuts := by
  intro r ed pin t cov lib
  have cut : Horizon r (userStart r t) t := ⟨pinned,cov,rfl⟩
  exact cut.wireOfRoute pin lib (fun first => views pin cov first lib)
    (returns (sig := r.signals) (bootPin r)) startup init sites route

end Harness.Proofs.Headline
