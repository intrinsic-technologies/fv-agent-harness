import Harness.Proofs.ProcessResultsCommand
import Harness.Proofs.ProcessToolsOrdinary

set_option autoImplicit false
namespace Harness.Proofs.ProcessWorkspace
open Harness.Spec.Runtime JobChannel.HTTPS.Agent
open Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.ProcessView (Call Next)

def RequestReturns (r : KernelRun) (k n : Nat) : Prop :=
  ∀ {j l s pc}, k ≤ j → l ≤ k+n → ProcessTools.Active r j 1 s →
    ProcessResults.Request s pc → Call large r.state 1 j → Next r.state 1 j l →
    ∃ t, ProcessResults.Resume r k n ⟨j,l⟩ s t pc ∧ ProcessTools.Active r l 1 t

def ParentReturns : Prop :=
  ∀ {r : KernelRun} {k n : Nat}, Kernel → r.Covered (k+n) →
    ToolsView r k n → RequestReturns r k n

end Harness.Proofs.ProcessWorkspace
