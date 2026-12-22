import Harness.Proofs.ProcessDisclosureBefore
import Harness.Proofs.ProcessDisclosureCounter
import Harness.Proofs.ChildBirthView

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
set_option backward.isDefEq.lazyWhnfCore true
namespace Harness.Proofs.ProcessDisclosure.Capture
open Harness.Spec.Headline
open Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.ProcessView (User Away pid)
open Kernel.Proofs.Direct.ProcessSwitch (ChoiceVisits)
open JobChannel.HTTPS.Agent JobChannel.HTTPS.Agent.ProcessTools
open Harness.Spec.Runtime ToolsShared

attribute [local irreducible] Harness.Spec.Runtime.Run.state
variable {r : KernelRun} {k n j i birth : Nat} {q : Fin 16} {s : CPU}

theorem ChildOrigin.closeUsing (origin : ChildOrigin r k j q 1 i birth)
    (choose : ChoiceVisits) (kernel : Kernel) (cov : r.Covered (k+n))
    (pv : ToolsView r k n)
    (follow : Follows r k n q) (parent : ParentAtFork r i s)
    (big : 3 ≤ q.val) (hi : j < k+n) (call : Transport.entered large r.state j q) :
    ∃ h a u, h ≤ j ∧ InitialCall r birth q h ∧ birth < a ∧ a ≤ h ∧
      User r.state a q ∧ Away r.state q birth a ∧ AtClose r q a h s u ∧
      ∀ v, h ≤ v → v ≤ j → pid r.state v q = pid r.state j q := by
  apply origin.closeBefore kernel cov pv follow parent hi call
  intro a lo le user away
  exact origin.firstViewUsing choose (cov.mono (Nat.le_trans le (Nat.le_of_lt hi)))
    big lo le user away

end Harness.Proofs.ProcessDisclosure.Capture
