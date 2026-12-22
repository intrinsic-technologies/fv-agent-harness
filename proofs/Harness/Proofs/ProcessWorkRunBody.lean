import Harness.Proofs.ProcessWorkRunObserved
import Harness.Proofs.ProcessToolsRunSession
import Harness.Proofs.ProcessWorkspacePrefixSpec
import Harness.Proofs.ProcessCut

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 1400000
namespace Harness.Proofs.ProcessWorkRun
open JobChannel.HTTPS.Agent JobChannel.HTTPS.Agent.ProcessResults
open JobChannel.Harness Harness.Spec.Runtime Harness.Spec.Headline
open Kernel.Spec.Guarantees
open ToolsShared Harness.Proofs.ProcessDisclosure
open ProcessResults.Run (PumpSession PartialPump PartialWait GuardedTails)
open ProcessTools (RunSession RunBody)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

attribute [local irreducible] Harness.Spec.Runtime.Run.state
variable {r : KernelRun} {k n i : Nat} {f : Frame} {s : CPU} {a : Tools.Action} {live : Live}

theorem runOpening (g : RunSession Observed r k n i f a s live)
    (tool : a.tool = .run) (free : ProcessWorkspace.AllocationVacancy r k (n-1))
    (retained : Capture.PendingRetention r k n) : Opening r k n i f a s live False where
  past := g.past
  bound := g.bound
  route := fun now path => .inr (g.route now path)
  resume := by
    intro es j t pc now req call
    obtain ⟨e,u,ord,actual,reply,next⟩ := g.resume now req (by
      intro h lo hi there issue
      have sample := (g.active there).toSample
      exact ⟨call.safe tool sample,call.observe req retained (g.past there) (g.bound there) sample⟩)
    refine .inr ⟨e,u,ord,actual,reply,next,?_⟩
    intro number _
    exact free e.issue reply.lo (earlier reply) reply.call
      (by change e.nr r ∈ [4,27]; rw [number]; decide)

theorem runPump (g : RunSession Observed r k n i f a s live)
    (user : FirstUser r.state k) (retained : Capture.PendingRetention r k n) :
    PumpSession r k n i f a live False where
  past := g.past
  bound := g.bound
  here := fun now => (g.active now).toSample
  maps := fun now => (g.active now).toSample.maps
  route := fun now path => .inr (g.route now path)
  resume := by
    intro es j t pc now req call opened
    apply Or.inr
    apply g.resume now req
    intro h lo hi there issue
    have sample := (g.active there).toSample
    have past := g.past there
    have bound := g.bound there
    exact ⟨pumpSafe user retained past bound sample call opened,
      pumpObserve user retained past bound sample call opened⟩

theorem runBody (user : FirstUser r.state k)
    (files : ProcessView.Files.History large r.state k (k+n))
    (free : ProcessWorkspace.AllocationVacancy r k (n-1)) (allocate : Capture.Allocate r k n)
    (retained : Capture.PendingRetention r k n) (drain : PartialPump r k n)
    (wait : PartialWait r k n) (tails : GuardedTails) : RunBody Observed r k n := by
  intro i f a live j s g tool now entry _
  exact (guardedRun (runOpening g tool free retained) (runPump g user retained)
    files allocate drain wait tails tool now entry).resolve_left id

open ProcessWorkspace (AfterStart ForPrefix)

theorem fromCuts {P : KernelRun → Nat → Nat → Prop} (all : Capture.AtCuts P) :
    AfterStart P := by
  intro r ed pin k n user cov
  have eq : userStart r (k+n) = k := by
    rcases (ProcessCut.start r (k+n)).2 with seen | ⟨_,none⟩
    · exact seen.unique user
    · exact (none k (Nat.le_add_right _ _) user.1).elim
  have one := all r ed pin (k+n) cov
  rw [eq,Nat.add_sub_cancel_left] at one
  exact one

theorem bodyForPrefix
    (files : AfterStart fun r k n => ProcessView.Files.History large r.state k (k+n))
    (allocate : Capture.AtCuts Capture.Allocate) (retained : Capture.AtCuts Capture.PendingRetention)
    (drain : Capture.AtCuts PartialPump) (wait : Capture.AtCuts PartialWait) (tails : GuardedTails) :
    ForPrefix (RunBody Observed) := by
  intro r ed pin k n user cov prior _
  exact runBody user (files r ed pin k n user cov) prior (fromCuts allocate r ed pin k n user cov)
    (fromCuts retained r ed pin k n user cov) (fromCuts drain r ed pin k n user cov)
    (fromCuts wait r ed pin k n user cov) tails

end Harness.Proofs.ProcessWorkRun
