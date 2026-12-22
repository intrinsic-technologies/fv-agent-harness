import Harness.Proofs.ProcessToolsManifest
import Harness.Proofs.ProcessToolsCut
import Harness.Proofs.ProcessToolsResume

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1600000
set_option maxRecDepth 16384

namespace JobChannel.HTTPS.Agent.ProcessTools
open Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.ProcessView (FirstVisit Next Call Attribution)
open Harness.Spec.Runtime Harness.Spec.Headline
open ToolsShared ToolsEffects
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {r : KernelRun} {k n j l : Nat} {s t : CPU} {who : Attribution}

theorem below_gate (low : s.RIP.toNat < 0x1000018d9) : OffGate s := by
  constructor
  · intro eq
    rw [eq] at low
    exact (by decide : ¬ ToolIO.toolArgsReturnPC.toNat < 0x1000018d9) low
  · intro eq
    rw [eq] at low
    exact (by decide : ¬ ToolIO.dispatchPC.toNat < 0x1000018d9) low

theorem Path.early (p : ToolsArgs.ParserRoute s t) : Path OffGate s t := by
  induction p with
  | nil => exact .nil _
  | cons low step _ ih => exact .cons (below_gate low) step ih

def NoCalls (r : KernelRun) (j : Nat) : Prop :=
  ∀ h < j, ¬ Call large r.state 1 h

theorem NoCalls.first (vis : FirstVisit r.state 1 j) : NoCalls r j :=
  fun h lt call => vis.2 h lt ⟨call.1,call.2.1⟩

theorem NoCalls.next (fresh : NoCalls r j) (edge : Next r.state 1 j l)
    (miss : ¬ Call large r.state 1 j) : NoCalls r l := by
  intro m lt call
  by_cases prev : m < j
  · exact fresh m prev call
  by_cases same : m = j
  · subst m
    exact miss call
  exact edge.away m (by omega) lt ⟨call.1,call.2.1⟩

end JobChannel.HTTPS.Agent.ProcessTools
