import Kernel.Proofs.NetworkConfig
import Harness.Spec.Headline.Guarantees

namespace Harness.Proofs
open Harness.Spec Harness.Spec.Headline
set_option autoImplicit false

private abbrev exampleDeployment : Deployment where
  destination := Kernel.Spec.Guarantees.Definitions.testDestination
  host := "api.openai.com".toUTF8.data.toList
  anchor := (List.range 525).map fun i => Images.Service.referenceByte (0x28e60+i)
  hostLength := by decide
  anchorLength := by simp
  hostValid := by decide

open scoped Classical in
noncomputable instance selectedDeployment : Deployment :=
  if failure : ∃ d : Deployment, d.Permitted ∧ ¬ @Guarantees d then
    Classical.choose failure
  else exampleDeployment

noncomputable instance : Kernel.Proofs.NetworkConfig := ⟨selectedDeployment.destination⟩

theorem all_of_selected (proof : @Guarantees selectedDeployment) :
    ∀ d : Deployment, d.Permitted → @Guarantees d := by
  intro d ok
  apply Classical.byContradiction
  intro bad
  have ex : ∃ e : Deployment, e.Permitted ∧ ¬ @Guarantees e := ⟨d,ok,bad⟩
  unfold selectedDeployment at proof
  rw [dite_eq_left ex] at proof
  exact (Classical.choose_spec ex).2 proof

end Harness.Proofs
