import Harness.Proofs.ProcessDisclosureReached
import Harness.Proofs.ProcessDisclosureOrigin

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
set_option backward.isDefEq.lazyWhnfCore true
namespace Harness.Proofs.ProcessDisclosure.Capture
open Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.ProcessView (User Away pid)
open JobChannel.HTTPS.Agent JobChannel.HTTPS.Agent.ProcessTools
open Harness.Spec.Runtime ToolsShared

attribute [local irreducible] Harness.Spec.Runtime.Run.state
variable {r : KernelRun} {k n i birth j : Nat} {q : Fin 16} {s : CPU}

theorem ChildOrigin.closeBefore (origin : ChildOrigin r k j q 1 i birth)
    (kernel : Kernel) (cov : r.Covered (k+n))
    (pv : ToolsView r k n)
    (follow : Follows r k n q) (parent : ParentAtFork r i s)
    (hi : j < k+n) (call : Transport.entered large r.state j q)
    (image : ∀ a, birth < a → a ≤ j → User r.state a q → Away r.state q birth a →
      ForkView r i q a) :
    ∃ h a u, h ≤ j ∧ InitialCall r birth q h ∧ birth < a ∧ a ≤ h ∧
      User r.state a q ∧ Away r.state q birth a ∧ AtClose r q a h s u ∧
      ∀ v, h ≤ v → v ≤ j → pid r.state v q = pid r.state j q := by
  obtain ⟨h,le,initial,earliest⟩ := origin.firstIssue call
  obtain ⟨a,lo,ah,user,away⟩ := firstChildVisit initial
  have fork := image a lo (Nat.le_trans ah le) user away
  obtain ⟨low,_,entry,_,ap,_,_,_,held⟩ := earliest
  obtain ⟨u,atClose⟩ := parent.reachClose kernel cov pv follow low ⟨entry.1,entry.2.1⟩
    ap lo ah user away fork (Nat.lt_of_le_of_lt le hi) initial
    (fun v l u => (held v (Nat.le_of_lt l) u).2)
  obtain ⟨_,_,_,_,_,_,_,_,through⟩ := origin
  exact ⟨h,a,u,le,initial,lo,ah,user,away,atClose,
    fun v lower upper => (through v (Nat.le_trans (Nat.le_of_lt initial.1) lower) upper).2⟩

end Harness.Proofs.ProcessDisclosure.Capture
