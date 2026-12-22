import Harness.Proofs.IrqReleaseDerive
import Harness.Proofs.IrqReleaseSafety
import Harness.Proofs.IrqConstruct
import Harness.Proofs.IrqLocality
import Harness.Proofs.IrqMaskedPrefix
import Harness.Proofs.IrqCoreStep
import Harness.Proofs.IrqNicPhysical
import Harness.Proofs.IrqVm
import Harness.Proofs.IrqPhysical

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.Release

open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees Harness.Spec.Runtime
open Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open Low Low.Channel
open Low.Sched (M)

def PhysicalReturn (v : Irq.View) (P : Nat → Prop) (t : Nat) : Prop :=
  ∃ l, t = v.cut l ∧ P l ∧
    ResumesAs (v.state l).cpu (v.real.state t).cpu ∧
    (∀ x : Word, Direct.Protected x → ¬ Ist2Frame x →
      (M v.real t)[x]? = (v.state l).cpu.external[x]?) ∧
    NmiBurst v.real t (v.hit l) ∧
    ResumesAs (v.state l).cpu (v.real.state (v.hit l)).cpu ∧
    (∀ x : Word, ¬ Ist2Frame x → (M v.real (v.hit l))[x]? = (v.state l).cpu.external[x]?) ∧
    (∀ j, t ≤ j → j < v.hit l → NoIssue v.real j)

end JobChannel.HTTPS.Agent.Release
