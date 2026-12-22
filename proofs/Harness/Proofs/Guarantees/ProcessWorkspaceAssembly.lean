import Harness.Proofs.ProcessWorkspacePrefix
import Harness.Proofs.Guarantees.ProcessWorkspaceCuts

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
namespace Harness.Proofs.ProcessWorkspace
open Harness.Spec.Headline Harness.Spec.Runtime
open Kernel.Spec.Guarantees (FirstUser)
open Harness.Proofs.ProcessToolFiles
open JobChannel.HTTPS.Agent

theorem assemble
    (file : ∀ (r : KernelRun) (ed : JobChannel.Controller.Edition), PinnedRun r ed →
      ∀ t, r.Covered t → Headline.FileEvidence r t)
    (kept : ∀ (r : KernelRun) (k n : Nat), FirstUser r.state k → r.Covered (k+n) →
      OpenHistory r k (k+n))
    (bytes : ∀ (r : KernelRun) (k n : Nat), FirstUser r.state k → r.Covered (k+n) →
      ByteHistory r k (k+n))
    (roles : AfterStart fun r k n => PipeOnlyRoles r k (k+n))
    (ordinary : ForPrefix OpenNotRun) (pipes : ForPrefix PipeRun)
    (net : ForPrefix ParentNetwork)
    (direct : ForPrefix Direct) (released : ForPrefix PipeClosed)
    (physical : ForPrefix fun r k n =>
      OpenClosed r k n → PipeClosed r k n → AllocationVacancy r k n)
    (run : AfterStart fun r k n =>
      AllocationVacancy r k n → OpenTwo r k n → ProcessWorkRun.Run r k n) : AtCuts := by
  have vacant := allocations
    (fun r ed pinned k n first cov => (file r ed pinned _ cov).history k n first rfl)
    ordinary pipes direct released physical
  have done := prefix_complete vacant direct
  refine atCuts file kept bytes roles (prefix_complete vacant net)
    (fun r ed p k n f c => (done r ed p k n f c).startup)
    (fun r ed p k n f c => (done r ed p k n f c).rejected)
    (fun r ed p k n f c => (done r ed p k n f c).listing)
    (fun r ed p k n f c => (done r ed p k n f c).read)
    (fun r ed p k n f c => (done r ed p k n f c).write)
    (fun r ed p k n f c => (done r ed p k n f c).stat)
    (fun r ed p k n f c => (done r ed p k n f c).chmod)
    (fun r ed p k n f c => (done r ed p k n f c).rename) ?_
  intro r ed pinned k n first cov
  have prior := vacant r ed pinned k (n-1) first (cov.mono (by omega))
  exact run r ed pinned k n first cov (vacant r ed pinned k n first cov)
    (openTwo_of_earlier cov prior)

end Harness.Proofs.ProcessWorkspace
