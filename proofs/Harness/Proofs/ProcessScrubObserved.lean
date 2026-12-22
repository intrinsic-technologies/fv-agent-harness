import Harness.Proofs.ProcessScrubTrace
import Harness.Proofs.ProcessTransportColdOnce
import Harness.Proofs.ServiceObservable

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
set_option backward.isDefEq.lazyWhnfCore true
namespace Harness.Proofs.ProcessScrub
open Harness.Spec.Headline
open Harness.Spec.Runtime (large)
open JobChannel.HTTPS.Agent
open Kernel.Spec.Guarantees.ProcessView (User Call nr)
attribute [local irreducible] Harness.Spec.Runtime.Run.state

theorem Step.prior {r : KernelRun} {k t j l : Nat}
    (step : Step r k t j) (jl : j < l) (lt : l ≤ t) (visit : User r.state l 0)
    (call : Call large r.state 0 j) : nr r.state j ∈ [0,1,32,33,34,35,36] := by
  have ok := step.allowed call
  have ne : nr r.state j ≠ 25 := fun eq => step.exited call eq l jl lt visit
  simp only [List.mem_cons,List.not_mem_nil,or_false,ne,false_or] at ok
  simpa only [List.mem_cons,List.not_mem_nil,or_false] using ok

theorem Observed.pageOnce (h : Observed) : PageOnce := by
  intro r ed pin k t first kt cov lib a j ka aj jt entry
  apply Bool.eq_false_iff.mpr
  intro later
  obtain ⟨left,right,_⟩ := ServiceObservable.arrival_iff.mp later
  have step := (h r ed pin k t first kt cov lib).1 j (by omega) jt
  exact Bool.false_ne_true ((step.ordinary left right a ka aj entry).1.symm.trans later)

theorem Observed.issued (h : Observed) : Issued := by
  intro r ed pin k t first kt cov lib i ki it _
  have all := (h r ed pin k t first kt cov lib).1
  have now := all i ki it
  exact ⟨fun _ lo lt seen => now.afterLaunch lo lt seen,now.destination⟩

theorem Observed.userWrites (h : Observed) : UserWrites := by
  intro r ed pin k t first kt cov lib a ka _ page j aj jt left right
  have step := (h r ed pin k t first kt cov lib).1 j (by omega) jt
  exact (step.ordinary left right a ka aj page).2

theorem Observed.postReturns (h : Observed) : PostReturns := by
  intro r ed pin k t first kt cov lib call i ki it post
  exact ((h r ed pin k t first kt cov lib).1 i ki it).post post call

theorem Observed.calls (h : Observed) : Calls := by
  intro r ed pin k t first kt cov lib
  exact (h r ed pin k t first kt cov lib).2

end Harness.Proofs.ProcessScrub
