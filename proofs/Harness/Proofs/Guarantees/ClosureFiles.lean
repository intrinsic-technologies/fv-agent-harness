import Harness.Proofs.Guarantees.FileHistoryProtection
import Harness.Proofs.Guarantees.FileHistoryProtectionSpec
import Kernel.Proofs.ProcessOutside
import Kernel.Proofs.ProcessSwitchReady

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
namespace Harness.Proofs.Headline
open Harness.Spec.Headline JobChannel.HTTPS.Agent
open JobChannel.Controller (Edition)
open Kernel.Spec.Guarantees (Booted)
open Kernel.Proofs.Direct (pin pin_eq_pinned)
open Kernel.Proofs.Direct.ProcessSwitch (AnswerReturns)
open Kernel.Proofs.Direct.ProcessFiles (OutsideUpdates)

def FileAccessIsolationAtCuts : Prop :=
  ∀ (r : KernelRun) (ed : Edition), PinnedRun r ed → ∀ t, r.Covered t →
    let k := userStart r t
    RoleRights r t ∧ HiddenReadsConfined r t ∧ HostSecretIsolated r k (t-k)

def ChildConfinementAtCuts : Prop :=
  ∀ (r : KernelRun) (ed : Edition), PinnedRun r ed → ∀ t, r.Covered t →
    let k := userStart r t
    ChildConfinement r k (t-k)

def FilesOutsideWorkUnchangedAtCuts : Prop :=
  ∀ (r : KernelRun) (ed : Edition), PinnedRun r ed → ∀ t, r.Covered t →
    let k := userStart r t
    FilesOutsideWorkUnchanged r k (t-k)

variable (returns : ∀ {w e sig b}, Booted pin w e b → AnswerReturns w e sig b)
  (updates : OutsideUpdates)

include returns updates in
theorem closeFileAccessIsolation : FileAccessIsolationAtCuts := by
  intro r ed run t cov
  obtain ⟨roles,reads⟩ := rolesAndReads cov
  exact ⟨roles,reads,(fileProtectionAtCuts (@returns) updates cov).1.1⟩

include returns updates in
theorem closeChildConfinement : ChildConfinementAtCuts :=
  fun _ _ _ _ cov => (fileProtectionAtCuts (@returns) updates cov).1

theorem closeOutsideFilesUnchanged (outside : OutsideUpdates) : FilesOutsideWorkUnchangedAtCuts := by
  intro r ed run t cov
  change FilesOutsideWorkUnchanged r (userStart r t) (t - userStart r t)
  obtain ⟨le,first | ⟨eq,_⟩⟩ := ProcessCut.start r t
  · have hb : Booted pin r.world r.env r.initial := by
      rw [pin_eq_pinned]
      exact r.boot
    exact ProcessToolFiles.outside_at_cut pin_eq_pinned (ProcessCut.covered cov) first
      (outside (sig := r.signals) hb cov _ _ first (Nat.le_of_eq (Nat.add_sub_of_le le)))
  · rw [eq, Nat.sub_self]
    exact ProcessToolFiles.outside_refl r t

end Harness.Proofs.Headline
