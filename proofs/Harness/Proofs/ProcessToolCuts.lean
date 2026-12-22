import Harness.Spec.Headline.Run
import Harness.Proofs.ProcessToolAttribution
import Harness.Proofs.ProcessToolChildren

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 8192

namespace Harness.Proofs.ProcessToolFiles

open Kernel.Spec.Guarantees Kernel.Spec.Execution
open Harness.Spec.Headline JobChannel.HTTPS.Agent

variable {r : KernelRun} {t : Nat}

theorem no_user_start (early : (r.state (userStart r t)).cpu.CPL ≠ 3) :
    userStart r t = t := by
  unfold userStart at *
  cases pick : (List.range t).find? (fun j => (r.state j).cpu.CPL == 3) with
  | none => rfl
  | some k =>
    rw [pick] at early
    have user : (r.state k).cpu.CPL = 3 := by simpa using List.find?_some pick
    exact False.elim (early user)

theorem before_user (integrity : ProtectedFileIntegrity Spec.Runtime.large)
    (cov : r.Covered t) (early : (r.state (userStart r t)).cpu.CPL ≠ 3) :
    let k := userStart r t
    let n := t-k
    HostSecretIsolated r k n ∧ CommandsAccepted r k n ∧ WorkspaceCalls r k n ∧
      ChildConfinement r k n ∧ FilesOutsideWorkUnchanged r k n := by
  have eq := no_user_start early
  rw [eq] at early ⊢
  dsimp only
  rw [Nat.sub_self]
  have host := host_before_user integrity cov early
  refine ⟨host, commands_before_user early, workspace_zero _ _, ⟨host, ?_, ?_⟩, outside_refl _ _⟩
  · intro j p lo hi child user
    have atCut : j = t := by omega
    subst j
    exact False.elim (early user.1)
  · intro j p lo hi
    omega

end Harness.Proofs.ProcessToolFiles
