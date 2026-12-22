import Harness.Proofs.ProcessWorkspaceRolesSpec
import Harness.Proofs.ProcessPinned

set_option autoImplicit false
namespace Harness.Proofs.ProcessWorkspace
open Harness.Proofs.ProcessToolFiles
open Kernel.Spec Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open Kernel.Proofs.Direct (pin pin_eq_pinned)

theorem noFilesAt (p : Fin 16)
    (excluded : ∀ {w e sig b j}, Booted pin w e b → Execution.CoveredPrefix e sig b j →
      User (Execution.traceWith e sig b) j p →
      ∀ fd o u, ¬ Files.File (Execution.traceWith e sig b j) p fd o u) :
    NoFilesAt p := by
  intro r _ _ k n _ cov user
  have boot : Booted pin r.world r.env r.initial := by rw [pin_eq_pinned]; exact r.boot
  exact excluded (sig := r.signals) (j := k+n) boot cov user

theorem pipeOnlyRoles (service : ServiceNoFiles) (controller : NoFilesAt 2) :
    AfterStart fun r k n => PipeOnlyRoles r k (k+n) := by
  intro r ed pinned k n first cov j p lo hi user small other
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le lo
  have ne : p.val ≠ 1 := fun eq => other (Fin.ext eq)
  rcases (show p.val = 0 ∨ p.val = 2 by omega) with eq | eq
  · have e : p = 0 := Fin.ext eq
    subst p
    exact service r ed pinned k m first (cov.mono hi) user
  · have e : p = 2 := Fin.ext eq
    subst p
    exact controller r ed pinned k m first (cov.mono hi) user

theorem rolesOfKernel
    (excluded : ∀ {w e sig b j}, Booted pin w e b → Execution.CoveredPrefix e sig b j →
      ∀ p : Slot, p.val < 3 → p ≠ 1 → User (Execution.traceWith e sig b) j p →
      ∀ fd o u, ¬ Files.File (Execution.traceWith e sig b j) p fd o u) :
    AfterStart fun r k n => PipeOnlyRoles r k (k+n) := by
  refine pipeOnlyRoles (noFilesAt 0 ?_) (noFilesAt 2 ?_)
  · intro w e sig b j boot cov
    exact excluded boot cov 0 (by decide) (by decide)
  · intro w e sig b j boot cov
    exact excluded boot cov 2 (by decide) (by decide)

end Harness.Proofs.ProcessWorkspace
