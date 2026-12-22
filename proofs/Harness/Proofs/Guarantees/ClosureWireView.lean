import Harness.Proofs.Guarantees.ClosureWirePhysical
import Harness.Proofs.Guarantees.ClosureLaunch
import Harness.Proofs.Guarantees.ProcessWireJoinView

set_option autoImplicit false

namespace Harness.Proofs.Headline
open JobChannel.HTTPS.Agent.ServiceElf.Transport
open _root_.Kernel.Spec.Guarantees (Booted)
open _root_.Kernel.Proofs.Direct (pin)
open _root_.Kernel.Proofs.Direct.ProcessSwitch (AnswerReturns)

theorem closeWireTransportAtBootOfView (views : ServiceTrace.ViewAtTlsCut)
    (route : ServiceRoute) : WireAtCuts := by
  obtain ⟨_, returns, _, _, _, startup, _⟩ := closeLaunchAtBoot
  have answer : ∀ {w e sig b}, Booted pin w e b → AnswerReturns w e sig b := by
    intro w e sig b _
    exact @returns w e sig b
  exact wireAtCutsOfView views (@answer) startup guestCursor physicalServiceForms route

end Harness.Proofs.Headline
