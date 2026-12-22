import Harness.Proofs.ProcessToolsCut
import Harness.Proofs.ProcessResultsRoute

set_option autoImplicit false
namespace Harness.Proofs.ProcessWorkRun
open JobChannel.HTTPS.Agent JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup Harness.Spec.Headline ToolsShared
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

abbrev Guard := ProcessTools.Path ProcessTools.OffGate

variable {s t : CPU} {c : Region}

theorem guarded (p : ToolsTrace.LocalPath c s t)
    (lower : ToolIO.toolArgsReturnPC.toNat < (pcAt c.base).toNat ∧
      ToolIO.dispatchPC.toNat < (pcAt c.base).toNat := by decide) : Guard s t := by
  induction p with
  | nil => exact .nil _
  | @cons a b d inside step _ ih =>
    have bound := inside.1
    refine .cons ⟨?_,?_⟩ step ih
    · intro eq
      rw [eq] at bound
      exact (Nat.not_le_of_lt lower.1) bound
    · intro eq
      rw [eq] at bound
      exact (Nat.not_le_of_lt lower.2) bound

theorem route (p : Guard s t) : ProcessResults.Route s t := by
  induction p with
  | nil => exact .nil _
  | cons _ step _ ih => exact .cons step ih

end Harness.Proofs.ProcessWorkRun
