import Harness.Proofs.ProcessToolsMainCollect

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace JobChannel.HTTPS.Agent.ProcessTools.Main
open Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.ProcessView (Attribution Call User)
open Harness.Spec.Headline Harness.Spec.Runtime
open _root_.JobChannel.Harness
open Harness.Proofs.ProcessWorkspace (Startup)
open Harness.Proofs.ProcessWorkRun (ChildCalls)

variable {r : KernelRun} {k j n i u : Nat} {f : Frame} {P : RunCondition}
    {who : Attribution}

theorem Channels.limit (prior : Channels r k j) (le : u ≤ j) : Channels r k u :=
  fun h lo lt => prior h lo (Nat.lt_of_lt_of_le lt le)

theorem Channels.extend (prior : Channels r k j) (le : u ≤ k+n)
    (after : ∀ h, j ≤ h → h < u → h < k+n → Call large r.state 1 h → Observed P r k n h) :
    Channels r k u := by
  intro h lo lt call
  rcases Nat.lt_or_ge h j with earlier | later
  · exact prior h lo earlier call
  have issue := after h later lt (Nat.lt_of_lt_of_le lt le) call
  exact ⟨issue.parent,issue.close⟩

theorem Target.current (owns : CommandIssues r k n who)
    (setup : ChildCalls r k n → Startup r k n) (prior : PriorEntries r k n i)
    (now : ToolIO.Current r k u i f) (user : User r.state u 1) (visit : CommandVisit r k u)
    (issue : u < k+n → Call large r.state 1 u → Observed P r k n u)
    (other : u < k+n → Call large r.state 1 u →
      ProcessView.Endpoint r.state 1 u (Pipes.index _root_.JobChannel.Harness.Pipe.command) false →
      ProcessView.nr r.state u = 0 ∨ ProcessView.nr r.state u = 2 → False) :
    Target P r k n u := by
  refine ⟨visit,issue,?_⟩
  intro before away
  have same := taken_same owns user away (Nat.le_of_lt before) (Nat.le_refl _) (other before)
  have count := (current_later (l := k+n) now same).1
  rw [Nat.add_sub_cancel_left] at count
  exact ⟨setup,prior.done (by omega)⟩

theorem Target.quiet (owns : CommandIssues r k n who)
    (setup : ChildCalls r k n → Startup r k n) (prior : PriorEntries r k n i)
    (now : ToolIO.Current r k u i f) (user : User r.state u 1) (visit : CommandVisit r k u)
    (miss : u < k+n → ¬ Call large r.state 1 u) : Target P r k n u :=
  Target.current owns setup prior now user visit (fun hi call => (miss hi call).elim)
    (fun hi call => (miss hi call).elim)

end JobChannel.HTTPS.Agent.ProcessTools.Main
