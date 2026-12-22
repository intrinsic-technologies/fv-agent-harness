import Kernel.Proofs.Guarantees
import Kernel.Proofs.Guarantees.CoveredRun.Egress
import Kernel.Proofs.Guarantees.CoveredRun.Ingress
import Kernel.Proofs.Guarantees.CoveredRun.Reads
import Kernel.Proofs.Guarantees.CoveredRun.Roles
import Kernel.Proofs.Guarantees.CoveredRun.Safety
import Kernel.Proofs.Guarantees.CoveredRun.Writes
import Kernel.Proofs.TokenReplay

set_option autoImplicit false
namespace Kernel.Statements
open Kernel.Spec.CoveredRun Kernel.Spec.PinnedKernel Kernel.Proofs.CoveredRun
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions

theorem egressGuarantee :
  ∀ d, Permitted d → ∀ (r : Run (configured d)) t, r.Covered t → FramesFromService r t :=
  fun d hd _ _ cov => framesFromService (fullGuarantees d hd) cov

theorem confinementGuarantee :
  ∀ d, Permitted d → ∀ (r : Run (configured d)) t, r.Covered t →
    RoleRights r t ∧ HiddenReadsConfined r t ∧ WritesConfined r t ∧ KernelSafeAt r t ∧
    TokenFileIsolated r t :=
  fun d hd _ _ cov =>
    let conf := (fullGuarantees d hd).2.1
    ⟨roleRights conf cov, hiddenReadsConfined conf cov, writesConfined conf cov,
      kernelSafeAt conf cov, tokenFileIsolated cov⟩

theorem ingressGuarantee :
  ∀ d, Permitted d → ∀ (r : Run (configured d)) t, r.Covered t → RejectedFramesIsolated r t :=
  fun d hd _ _ cov => rejectedFramesIsolated (fullGuarantees d hd).2.2 cov

theorem pinnedBootReachesUserMode :
  ∃ (r : Run pinnedKernel) (t : Nat), r.Covered (t + 1) ∧ (r.state t).cpu.CPL = 3 := by
  have h : Kernel.Proofs.ReachesUser pinnedKernel := by
    rw [← Kernel.Proofs.Configured.pinned]
    exact Kernel.Proofs.Guarantees.reachesUser_everyDestination testDestination
  obtain ⟨w, env, initial, boot⟩ := Kernel.Proofs.Internal.pinnedBootPremises.1
  obtain ⟨sig, t, covered, user⟩ := h boot
  exact ⟨⟨w, env, initial, sig, boot⟩, t, covered, user⟩

end Kernel.Statements
