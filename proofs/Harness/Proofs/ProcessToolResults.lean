import Harness.Proofs.ProcessCut
import Harness.Proofs.ProcessToolCuts
import Harness.Proofs.ProcessToolOutside
import Harness.Proofs.ProcessToolWorkspace

namespace Harness.Proofs.ProcessToolFiles
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open Kernel.Proofs.Direct.ProcessFiles
open Harness.Spec.Headline Harness.Spec.Headline.ToolIO Harness.Spec.Runtime
open JobChannel.HTTPS.Agent JobChannel.Harness
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

variable {r : KernelRun} {k n t : Nat}

theorem outside_prefix (pin : Kernel.Proofs.Direct.pin = large)
    (cov : r.Covered (k+n)) (first : FirstUser r.state k)
    (updates : ∀ m ≤ n, Update (fsRam r k) (fsRam r (k+m))) :
    ∀ m ≤ n, FilesOutsideWorkUnchanged r k m :=
  fun m le => outside_at_cut pin (cov.mono (Nat.add_le_add_left le k)) first (updates m le)

theorem child_at_cut (kernel : JobChannel.HTTPS.Agent.Kernel)
    (pin : Kernel.Proofs.Direct.pin = large) (cov : r.Covered t)
    (history : ∀ k n, FirstUser r.state k → k+n = t →
      Files.History large r.state k (k+n))
    (updates : ∀ k m, FirstUser r.state k → k+m ≤ t →
      Update (fsRam r k) (fsRam r (k+m))) :
    let k := userStart r t
    ChildConfinement r k (t-k) ∧ FilesOutsideWorkUnchanged r k (t-k) := by
  have cut := ProcessCut.covered cov
  obtain ⟨le,first | ⟨eq,early⟩⟩ := ProcessCut.start r t
  · have total := Nat.add_sub_of_le le
    have outside := outside_prefix pin cut first (fun m h => updates _ m first (by omega))
    exact ⟨protected_children pin (kernel.confinement.transport r.signals) cut
      (history _ _ first total) outside, outside _ (Nat.le_refl _)⟩
  · exact (before_user kernel.confinement.confinement.protectedFiles cov
      (early _ (Nat.le_of_eq eq))).2.2.2

theorem workspace_after_start (pin : Kernel.Proofs.Direct.pin = large)
    (cov : r.Covered (k+n)) (first : FirstUser r.state k)
    (files : Files.History large r.state k (k+n))
    (updates : ∀ m ≤ n, Update (fsRam r k) (fsRam r (k+m)))
    (kept : OpenHistory r k (k+n)) (bytes : ByteHistory r k (k+n))
    (roles : PipeOnlyRoles r k (k+n)) (births : Births r k (k+n))
    (execs : ExecIssues r k (k+n))
    (net : ∀ j p, k ≤ j → j < k+n → Transport.entered large r.state j p →
      ToolsImage r k j p → NoNetwork (r.state j) p)
    {s : Workspace.Scenario}
    (initial : s.files = Harness.Spec.ToolsEffects.manifest.map Harness.Spec.ToolsEffects.Entry.file)
    (issues : Issues r k n s) : WorkspaceCalls r k n :=
  workspace first.1 files (outside_prefix pin cov first updates) kept bytes roles births
    execs net initial issues

end Harness.Proofs.ProcessToolFiles
