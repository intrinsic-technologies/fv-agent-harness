import Harness.Proofs.ProcessWorkVisitsIsolation
import Harness.Proofs.ProcessWorkOpenParent
import Harness.Proofs.ProcessWorkspacePrefixSpec
import Harness.Proofs.ProcessCut

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

namespace Harness.Proofs.ProcessWorkspace
open JobChannel.HTTPS.Agent Harness.Spec.Runtime Harness.Spec.Headline
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open ProcessToolFiles (OpenHistory)
open Harness.Proofs.ProcessDisclosure

private theorem creationAfterStart (alloc : Capture.AtCuts Capture.Allocate) :
    AfterStart Capture.Allocate := by
  intro r ed pinned k n first cov
  have created := alloc r ed pinned (k+n) cov
  have eq : userStart r (k+n) = k := by
    obtain ⟨_,seen | ⟨_,early⟩⟩ := ProcessCut.start r (k+n)
    · exact Nat.le_antisymm (Nat.le_of_not_gt fun lt => seen.2 _ lt first.1)
        (Nat.le_of_not_gt fun lt => first.2 _ lt seen.1)
    exact (early k (Nat.le_add_right _ _) first.1).elim
  rw [eq,Nat.add_sub_cancel_left] at created
  exact created

theorem scratchForPrefix (kernel : Kernel)
    (history : AfterStart fun r k n => Files.History large r.state k (k+n))
    (kept : AfterStart fun r k n => OpenHistory r k (k+n))
    (steps : AfterStart ScratchSteps) (create : Capture.AtCuts Capture.Allocate)
    (parent : ForPrefix fun r k n => ScratchIsolated r k n → ProcessTools.ParentClasses r k n)
    (closed : ForPrefix fun r k n => ScratchIsolated r k n → ScratchClose r k n) :
    ForPrefix ScratchIsolated := by
  intro r ed pinned k n first cov
  induction n with
  | zero =>
    intro _ _ j lo hi
    omega
  | succ n ih =>
    intro prior two
    have sub : r.Covered (k+n) := cov.mono (by omega)
    have before : AllocationVacancy r k (n-1) := by
      intro j lo hi
      exact prior j lo (by omega)
    have earlier : OpenTwo r k n := by
      intro j lo hi call code t le
      exact two j lo (by omega) call code t (by omega)
    have safe := ih sub before earlier
    have classified := parent r ed pinned k n first sub before earlier safe
    have close := closed r ed pinned k n first sub before earlier safe
    exact scratchIsolated kernel cov first (history r ed pinned k (n+1) first cov)
      (kept r ed pinned k (n+1) first cov) (steps r ed pinned k (n+1) first cov)
      (creationAfterStart create r ed pinned k (n+1) first cov) classified
      (scratchCalls kernel sub first classified close) prior

end Harness.Proofs.ProcessWorkspace
