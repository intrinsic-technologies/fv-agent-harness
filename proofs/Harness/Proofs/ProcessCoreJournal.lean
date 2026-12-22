import Harness.Proofs.ProcessCoreEmissions
import Harness.Proofs.ProcessJournal

set_option autoImplicit false
namespace JobChannel.HTTPS.Agent.ProcessCore
open Harness.Spec.Runtime Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open JobChannel.HTTPS.Agent.Pipes

theorem CoreView.checked {r : KernelRun} {k n : Nat} (view : CoreView r k n)
    (kernel : Kernel) (first : FirstUser r.state k) : Checked r k (processTape r k) n := by
  apply checked_of_journal _ view.journal
  apply (BootInduct.launch kernel first).opened
  intro i hi
  unfold cap
  rw [Roles.procAddr_eq]
  exact view.launch.unused i hi

end JobChannel.HTTPS.Agent.ProcessCore
