import Harness.Proofs.Guarantees.FileCuts

namespace Harness.Proofs.Headline

open Harness.Spec.Headline JobChannel.HTTPS.Agent

set_option autoImplicit false

def FileProtectionAtCuts : Prop :=
  ∀ {r : KernelRun} {t : Nat}, r.Covered t →
    let k := userStart r t
    ChildConfinement r k (t-k) ∧ FilesOutsideWorkUnchanged r k (t-k)

end Harness.Proofs.Headline
