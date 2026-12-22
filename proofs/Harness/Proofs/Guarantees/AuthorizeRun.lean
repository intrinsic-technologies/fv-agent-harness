import Harness.Proofs.Guarantees.AuthorizeRunSpec
import Harness.Proofs.Headline.ProcessWireJoinSpec
import Harness.Proofs.Headline.ProcessWireJoinSteps
import Harness.Proofs.Guarantees.KernelClauses
import Harness.Proofs.Guarantees.ScheduledCore
import Kernel.Proofs.ClockCall.Physical
import Kernel.Proofs.ProcessBoundary
import Harness.Proofs.ProcessPinned
import Kernel.Proofs.ProcessSwitchScalar
import Kernel.Proofs.ProcessSwitchServiceResume
import Harness.Proofs.ProcessCut
import Harness.Proofs.ProcessServiceCallsAssemblySpec

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true

namespace Harness.Proofs.ServiceObservable.OnlineHistory

open Harness.Spec.Headline Harness.Proofs.Headline
open JobChannel.HTTPS.Agent JobChannel.HTTPS.Agent.ServiceElf.Transport
open Kernel.Spec.Guarantees (FirstUser Booted)
open Kernel.Proofs.Direct.ClockCall (History)
open Kernel.Proofs.Direct.ProcessSwitch (AnswerReturns)

private theorem firstAtCut {r : KernelRun} {k n : Nat}
    (first : FirstUser r.state k) : k = userStart r (k+n) := by
  rcases (ProcessCut.start r (k+n)).2 with began | ⟨_,none⟩
  · exact first.unique began
  · exact (none k (Nat.le_add_right _ _) first.1).elim

theorem runsAtCutsOfView (views : ServiceTrace.ViewAtTlsCut)
    (returns : ∀ {w e sig b}, Booted _root_.Kernel.Proofs.Direct.pin w e b → AnswerReturns w e sig b)
    (sites : ServiceForms) : RunsAtCuts := by
  intro r ed k n pin first cov tls
  have eq := firstAtCut (n := n) first
  have cut : Horizon r k (k+n) := ⟨pinned,cov,eq⟩
  have view : ViewAt r k (k+n) := by
    have atStart : FirstUser r.state (userStart r (k+n)) := by rw [← eq]; exact first
    have view := views pin cov atStart tls
    rw [← eq] at view
    exact view
  exact ⟨⟨ed,pin⟩,cut,first,view,tls,sites cut view,cut.dispatches view,
    cut.sendReturns (returns (sig := r.signals) (bootPin r))⟩

end Harness.Proofs.ServiceObservable.OnlineHistory
