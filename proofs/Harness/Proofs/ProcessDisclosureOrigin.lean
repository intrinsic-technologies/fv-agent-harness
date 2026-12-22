import Harness.Proofs.ProcessDisclosureForkOrder
import Harness.Proofs.ChildBirthSpec

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 700000
set_option backward.isDefEq.lazyWhnfCore true
namespace Harness.Proofs.ProcessDisclosure.Capture
open Harness.Spec.Headline
open Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.ProcessView (User pid)
open JobChannel.HTTPS.Agent
open Harness.Spec.Runtime

attribute [local irreducible] Harness.Spec.Runtime.Run.state
variable {r : KernelRun} {k n j : Nat} {q : Fin 16}

def ToolOrigins (r : KernelRun) (k n : Nat) : Prop :=
  ∀ j (q : Fin 16), k ≤ j → j ≤ k+n → 3 ≤ q.val → User r.state j q → ToolIO.ToolsImage r k j q →
    ∃ i birth, ChildOrigin r k j q 1 i birth

theorem toolOrigins (order : ForkOrder r k n) (origins : PhysicalOrigins r k n) :
    ToolOrigins r k n := by
  intro j q lo hi big user image
  obtain ⟨p,i,t,source⟩ := origins j q lo hi big user
  obtain ⟨low,lt,entry,nr,ap,ok,id,_,held⟩ := source
  have eq := (held t (Nat.le_refl _) (Nat.le_of_lt lt)).2
  have same := order.parent (p := p) image hi user big low lt ⟨entry,nr,ap,ok⟩
    (id.trans (congrArg UInt32.toNat eq))
  subst p
  exact ⟨i,t,low,lt,entry,nr,ap,ok,id,.inl rfl,held⟩

theorem toolOriginsAtCuts (order : AtCuts ForkOrder) (origins : AtCuts PhysicalOrigins) :
    AtCuts ToolOrigins := by
  intro r ed pinned t cov
  exact toolOrigins (order r ed pinned t cov) (origins r ed pinned t cov)

theorem ChildOrigin.firstIssue {i birth : Nat} (origin : ChildOrigin r k j q 1 i birth)
    (call : Transport.entered large r.state j q) :
    ∃ h, h ≤ j ∧ InitialCall r birth q h ∧ ChildOrigin r k h q 1 i birth := by
  obtain ⟨lo,lt,fork,nr,ap,ok,id,parent,held⟩ := origin
  have first : ∀ b, birth < b → b ≤ j → Transport.entered large r.state b q →
      ∃ h, h ≤ j ∧ InitialCall r birth q h ∧ ChildOrigin r k h q 1 i birth := by
    intro b
    induction b using Nat.strongRecOn with
    | ind b ih =>
      intro low hi event
      by_cases gap : ∀ u, birth < u → u < b → ¬ Transport.entered large r.state u q
      · have same := (held b (Nat.le_of_lt low) hi).2
        refine ⟨b,hi,⟨low,?_,event,gap⟩,lo,low,fork,nr,ap,ok,id,parent,?_⟩
        · exact (held birth (Nat.le_refl _) (Nat.le_of_lt lt)).2.trans same.symm
        · intro u l h
          have current := held u l (Nat.le_trans h hi)
          exact ⟨current.1,current.2.trans same.symm⟩
      · apply Classical.byContradiction
        intro missing
        apply gap
        intro u after before entered
        exact missing (ih u before after (Nat.le_trans (Nat.le_of_lt before) hi) entered)
  exact first j lt (Nat.le_refl _) call

end Harness.Proofs.ProcessDisclosure.Capture
