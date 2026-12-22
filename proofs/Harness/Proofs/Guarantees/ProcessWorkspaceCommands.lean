import Harness.Proofs.ProcessWorkspacePrefixSpec
import Harness.Proofs.ProcessWorkspaceSession
import Harness.Proofs.Guarantees.FileCuts

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
namespace Harness.Proofs.ProcessWorkspace
open Harness.Spec.Headline Harness.Spec.Runtime Harness.Proofs.ProcessToolFiles
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open JobChannel.HTTPS.Agent JobChannel.Harness

structure CommandInputs (r : KernelRun) (k n : Nat) : Prop where
  covered : r.Covered (k+n)
  first : FirstUser r.state k
  history : Files.History large r.state k (k+n)
  outside : ∀ m ≤ n, FilesOutsideWorkUnchanged r k m
  kept : OpenHistory r k (k+n)
  paths : Paths r k n
  two : OpenTwo r k n

def CommandProof (tool : Tool) : Prop :=
  ∀ {r : KernelRun} {k n : Nat}, CommandInputs r k n → DirectVisits r k n →
    Command r k n tool

theorem commandInputs
    (file : ∀ (r : KernelRun) (ed : JobChannel.Controller.Edition), PinnedRun r ed →
      ∀ t, r.Covered t → Headline.FileEvidence r t)
    (kept : ∀ (r : KernelRun) (k n : Nat), FirstUser r.state k → r.Covered (k+n) →
      OpenHistory r k (k+n))
    (paths : AfterStart Paths) : ForPrefix CommandInputs := by
  intro r ed pinned k n first cov _ two
  have ev := file r ed pinned (k+n) cov
  exact ⟨cov,first,ev.history k n first rfl,
    outside_prefix Kernel.Proofs.Direct.pin_eq_pinned cov first
      (fun m le => ev.updates k m first (Nat.add_le_add_left le k)),
    kept r k n first cov,paths r ed pinned k n first cov,two⟩

theorem directCommands (inputs : ForPrefix CommandInputs)
    (visits : ForPrefix DirectVisits)
    (startup : ForPrefix Startup) (rejected : ForPrefix Rejected)
    (listing : CommandProof .listDir) (read : CommandProof .readFile)
    (write : CommandProof .writeFile) (stat : CommandProof .stat)
    (chmod : CommandProof .chmod) (rename : CommandProof .rename) :
    ForPrefix Direct := by
  intro r ed pinned k n first cov prior two
  have data := inputs r ed pinned k n first cov prior two
  have walk := visits r ed pinned k n first cov prior two
  exact ⟨startup r ed pinned k n first cov prior two,
    rejected r ed pinned k n first cov prior two,
    listing data walk,read data walk,write data walk,stat data walk,
    chmod data walk,rename data walk⟩

end Harness.Proofs.ProcessWorkspace
