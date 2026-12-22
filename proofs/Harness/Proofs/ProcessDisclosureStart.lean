import Harness.Proofs.ProcessDisclosureReturn
import Harness.Proofs.ProcessDisclosureFirstVisits
import Harness.Proofs.ProcessDisclosureVisits

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
namespace Harness.Proofs.ProcessDisclosure.Capture
open Harness.Spec.Headline Harness.Spec.Headline.ResultIO
open Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.ProcessView (User Away pid)
open JobChannel.Startup
open JobChannel.HTTPS.Agent JobChannel.HTTPS.Agent.ProcessTools
open Harness.Spec.Runtime
open ToolsShared

attribute [local irreducible] Harness.Spec.Runtime.Run.state

def ForkParents (r : KernelRun) (k n : Nat) : Prop :=
  ∀ i, k ≤ i → i < k+n → Transport.entered large r.state i 1 →
    (r.state i).cpu.GPR[0].toNat = 22 → ∃ s, ParentAtFork r i s

variable {r : KernelRun} {k n j birth : Nat} {q : Fin 16}

theorem firstChildVisit (init : InitialCall r birth q j) :
    ∃ a, birth < a ∧ a ≤ j ∧ User r.state a q ∧ Away r.state q birth a := by
  have first : ∀ b, birth < b → b ≤ j → User r.state b q →
      ∃ a, birth < a ∧ a ≤ j ∧ User r.state a q ∧ Away r.state q birth a := by
    intro b
    induction b using Nat.strongRecOn with
    | ind b ih =>
      intro lo hi user
      by_cases gap : Away r.state q birth b
      · exact ⟨b,lo,hi,user,gap⟩
      · apply Classical.byContradiction
        intro none
        apply gap
        intro m lower upper atM
        exact none (ih m upper lower (by omega) atM)
  exact first j init.1 (Nat.le_refl _) ⟨init.2.2.1.1,init.2.2.1.2.1⟩

end Harness.Proofs.ProcessDisclosure.Capture
