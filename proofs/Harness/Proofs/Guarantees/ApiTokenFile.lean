import Harness.Proofs.Guarantees.SegmentClose
import Harness.Proofs.ProcessCut

/-! The descriptor interface is closed for every process. Only the service
can use the dedicated call. Neither result restricts what the remote peer sends. -/

set_option autoImplicit false

namespace Harness.Proofs
open Harness.Spec.Headline
open Kernel.Spec.Guarantees
open ProcessView.Files (File AtPath)
open JobChannel.Controller (Edition)
open JobChannel.HTTPS.Agent
open KernelRamfs (INO_HOST_KEY)

variable [d : Harness.Spec.Deployment]

/-- At every covered user-mode state, /secret/api_token names the protected inode,
no open regular file points to it, and every live process lacks read permission. -/
theorem apiTokenDescriptorsClosed (ok : d.Permitted) (r : KernelRun) (ed : Edition)
    (pin : PinnedRun r ed) (t : Nat) (cov : r.Covered t)
    (user : (r.state t).cpu.CPL = 3) :
    AtPath (fsRam r t) keyPath INO_HOST_KEY ∧
    (∀ o, KernelRamfs.kind (fsRam r t) o = 1 →
      KernelRamfs.obj (fsRam r t) o ≠ INO_HOST_KEY.val) ∧
    ∀ p, Transport.live ProcessView.link (r.state t) p →
      KernelRamfs.perm (fsRam r t) INO_HOST_KEY (KernelRamfs.procUid (fsRam r t) p) 4 = false := by
  obtain ⟨le, first | ⟨_, none⟩⟩ := ProcessCut.start r t
  · have limits := (Harness.Statements.pinnedConfinementGuarantee d ok).1 r ed pin t cov
    have key := limits.2.2.1.2.1 first.1
    rw [Nat.add_sub_of_le le] at key
    have closed := key.2.2.2.2.2.2 user
    exact ⟨key.1, closed.1, fun p live => (closed.2 p live).1⟩
  · exact (none t (Nat.le_refl _) user).elim

/-- This holds at entry, even if the call never returns. -/
theorem noApiTokenDescriptorRead (ok : d.Permitted) (r : KernelRun) (ed : Edition)
    (pin : PinnedRun r ed) (t : Nat) (cov : r.Covered t)
    (j : Nat) (lt : j < t) (p : Fin 16) : ¬ TokenDescriptorRead r j p :=
  ((Harness.Statements.pinnedConfinementGuarantee d ok).1 r ed pin t cov).2.2.2.1.2.1 j lt p

/-- Every other process gets a permission error on the dedicated token read. -/
theorem apiTokenReadDenied (ok : d.Permitted) (r : KernelRun) (ed : Edition)
    (pin : PinnedRun r ed) (t : Nat) (cov : r.Covered t)
    (j : Nat) (lt : j < t) (p : Fin 16)
    (entry : Transport.entered Harness.Spec.Runtime.large r.state j p)
    (read : (r.state j).cpu.GPR[0] = 36) (other : p ≠ 0)
    (l : Nat) (le : l ≤ t) (next : ProcessView.Next r.state p j l) :
    (r.state l).cpu.GPR[0] = 0xffffffffffffffff :=
  ((Harness.Statements.pinnedConfinementGuarantee d ok).1 r ed pin t cov).2.2.2.1.2.2.1
    j lt p entry read other l le next

/-- For a mapped service buffer, the return count and bytes agree with the
boot file. This is a consequence of the headline theorem without a TLS premise. -/
theorem serviceReadsApiToken (ok : d.Permitted) (r : KernelRun) (ed : Edition)
    (pin : PinnedRun r ed) (t : Nat) (cov : r.Covered t) : ServiceTokenRead r t :=
  ((Harness.Statements.pinnedConfinementGuarantee d ok).1 r ed pin t cov).2.2.2.1.2.2.2

end Harness.Proofs
