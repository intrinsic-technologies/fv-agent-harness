import Harness.Proofs.ProcessToolKey
import Harness.Proofs.ProcessToolReads
import Harness.Proofs.ProcessToolChildren
import Kernel.Proofs.ProcessFilesUser

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 8192

namespace Harness.Proofs.ProcessToolFiles

open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView Kernel.Spec.Execution
open Harness.Spec.Headline Harness.Spec.Runtime JobChannel.HTTPS.Agent
open Kernel.Proofs.Direct.ProcessFiles

variable {r : KernelRun} {k n : Nat}

theorem host_secret (pin : Kernel.Proofs.Direct.pin = large)
    (cov : r.Covered (k+n)) (files : Files.History large r.state k (k+n))
    (outside : FilesOutsideWorkUnchanged r k n) :
    HostSecretIsolated r k n := by
  have hb : Booted Kernel.Proofs.Direct.pin r.world r.env r.initial := by
    rw [pin]
    exact r.boot
  refine ⟨intact hb cov, ?_, physical_reads files ?_ ?_⟩
  · intro start
    obtain ⟨path,generation,owner,mode,contents,_⟩ :=
      keyAtUser hb (cov.mono (show k ≤ k+n by omega)) start
    refine key_at_cut outside path ⟨generation,owner,mode⟩ contents ?_ ?_
    · intro user
      exact noKeyFile (userStep hb cov user).1
    · intro user
      exact (userStep hb cov user).2.2
  · intro j _ hi user
    exact noKeyFile (userStep hb (cov.mono (Nat.le_of_lt hi)) user).1
  · intro j _ hi user u other pos lt
    obtain ⟨key,fs,_⟩ := userStep hb (cov.mono (Nat.le_of_lt hi)) user
    exact noAlias hb.1 key fs other pos lt

theorem protected_children (pin : Kernel.Proofs.Direct.pin = large)
    (transport : NetworkTransportIsolation large r.signals)
    (cov : r.Covered (k+n)) (files : Files.History large r.state k (k+n))
    (outside : ∀ m ≤ n, FilesOutsideWorkUnchanged r k m) :
    ChildConfinement r k n :=
  child_confinement transport cov (host_secret pin cov files (outside n (Nat.le_refl _))) outside

end Harness.Proofs.ProcessToolFiles
