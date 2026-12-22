import Kernel.Spec.Guarantees.Configured
import Kernel.Spec.CoveredRun.Run

namespace Kernel.Proofs.CoveredRun
open Kernel.Spec.CoveredRun Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false

theorem kernelSafeAt {d : Destination} (conf : ConfinementGuarantee (configured d) d)
    {r : Run (configured d)} {t : Nat} (cov : r.Covered t) : KernelSafeAt r t := by
  have mem := conf.confinement
  have image := mem.kernelImage r.world r.env r.signals r.initial r.boot t cov
  obtain ⟨initial, boot, safe⟩ := mem.safety.1 r.world r.env r.boot.1 r.boot.2.1
  have same := Option.some.inj (boot.symm.trans r.boot.2.2)
  subst initial
  have steps := safe r.signals
  exact ⟨image.1, mem.interruptsClear r.world r.env r.signals r.initial r.boot t cov,
    steps.1 t cov, fun ring0 => ⟨image.2 ring0, steps.2 t cov ring0⟩⟩

end Kernel.Proofs.CoveredRun
