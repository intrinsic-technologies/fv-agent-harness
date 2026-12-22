import Harness.Proofs.ProcessWorkspaceInputs
import Harness.Proofs.ProcessWorkspaceScenario
import Harness.Proofs.ProcessWorkRunSpec
import Harness.Proofs.Guarantees.FileCuts
import Kernel.Proofs.ProcessForkTools
import Kernel.Proofs.ProcessForkReplay

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

namespace Harness.Proofs.ProcessWorkspace
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open Kernel.Proofs.Direct (pin pin_eq_pinned)
open Kernel.Proofs.Direct.ProcessFiles (ForkReplay forkReceipt forkBirthsOf)
open Harness.Spec.Headline Harness.Spec.Headline.ToolIO Harness.Spec.Runtime
open Harness.Proofs.ProcessToolFiles
open JobChannel.HTTPS.Agent JobChannel.Harness

variable {r : KernelRun} {k n : Nat}

theorem births (first : FirstUser r.state k) (cov : r.Covered (k+n)) :
    Births r k (k+n) := by
  have boot : Booted pin r.world r.env r.initial := by rw [pin_eq_pinned]; exact r.boot
  have replay : ForkReplay r.world r.env r.signals r.initial := by
    exact fun {_ _ _ _ _} entry issued number before user =>
      forkReceipt entry issued number before user
  intro q j child _lo hi seen
  have origin := forkBirthsOf replay boot first (cov.mono hi) seen child
  dsimp only at origin
  rw [pin_eq_pinned] at origin
  exact origin

theorem afterEntry (first : FirstUser r.state k) (cov : r.Covered (k+n))
    (file : Headline.FileEvidence r (k+n))
    (kept : OpenHistory r k (k+n)) (bytes : ByteHistory r k (k+n))
    (roles : PipeOnlyRoles r k (k+n))
    (net : ParentNetwork r k n)
    (startup : Startup r k n) (rejected : Rejected r k n)
    (listing : Command r k n .listDir) (read : Command r k n .readFile)
    (write : Command r k n .writeFile) (stat : Command r k n .stat)
    (chmod : Command r k n .chmod) (rename : Command r k n .rename)
    (run : ProcessWorkRun.Run r k n) : WorkspaceCalls r k n := by
  obtain ⟨s,initial,issues⟩ :=
    scenario startup rejected listing read write stat chmod rename run.1
  refine workspace_after_start pin_eq_pinned cov first (file.history k n first rfl)
    (fun m le => file.updates k m first (Nat.add_le_add_left le k))
    kept bytes roles (births first cov) run.2.1 ?_ initial issues
  intro j p lo hi call image
  rcases image with parent | child
  · subst p
    exact net j lo hi call
  · exact run.2.2 j p lo hi call (.inr child) child.1

theorem atCuts
    (file : ∀ (r : KernelRun) (ed : JobChannel.Controller.Edition), PinnedRun r ed →
      ∀ t, r.Covered t → Headline.FileEvidence r t)
    (kept : ∀ (r : KernelRun) (k n : Nat), FirstUser r.state k → r.Covered (k+n) →
      OpenHistory r k (k+n))
    (bytes : ∀ (r : KernelRun) (k n : Nat), FirstUser r.state k → r.Covered (k+n) →
      ByteHistory r k (k+n))
    (roles : AfterStart fun r k n => PipeOnlyRoles r k (k+n))
    (net : AfterStart ParentNetwork)
    (startup : AfterStart Startup) (rejected : AfterStart Rejected)
    (listing : AfterStart fun r k n => Command r k n .listDir)
    (read : AfterStart fun r k n => Command r k n .readFile)
    (write : AfterStart fun r k n => Command r k n .writeFile)
    (stat : AfterStart fun r k n => Command r k n .stat)
    (chmod : AfterStart fun r k n => Command r k n .chmod)
    (rename : AfterStart fun r k n => Command r k n .rename)
    (run : AfterStart ProcessWorkRun.Run) : AtCuts := by
  intro r ed pinned t covered
  obtain ⟨_,first | ⟨early,_⟩⟩ := ProcessCut.start r t
  · have cov := ProcessCut.covered covered
    exact afterEntry first cov (file r ed pinned _ cov)
      (kept r _ _ first cov) (bytes r _ _ first cov)
      (roles r ed pinned _ _ first cov) (net r ed pinned _ _ first cov)
      (startup r ed pinned _ _ first cov) (rejected r ed pinned _ _ first cov)
      (listing r ed pinned _ _ first cov) (read r ed pinned _ _ first cov)
      (write r ed pinned _ _ first cov) (stat r ed pinned _ _ first cov)
      (chmod r ed pinned _ _ first cov) (rename r ed pinned _ _ first cov)
      (run r ed pinned _ _ first cov)
  · rw [early,Nat.sub_self]
    exact workspace_zero r t

end Harness.Proofs.ProcessWorkspace
