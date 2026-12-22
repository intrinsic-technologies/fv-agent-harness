import Harness.Spec.Agent.Confinement
import Kernel.Spec.Guarantees.Transport

variable [deployment : Harness.Spec.Deployment]
set_option autoImplicit false

namespace Harness.Spec.Confinement

open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
open JobChannel.HTTPS.Agent JobChannel.HTTPS.Agent.Low.Sched

/-- A descriptor holds `0` (empty) or a 1-based open-file table index. -/
def FdValidTable (m : Ram) (slot : Fin 16) : Prop :=
  ∀ j : Fin 32, fdOfile m slot j ≤ 128

/-- Kind `3` is a pipe read end and `4` a pipe write end. -/
def BootObject (r : KernelRun) (t n : Nat) : Prop :=
  let addr := Transport.openFileAddr KernelLinkMap.pinned (n - 1)
  let kind := (ramReadU32 (M r t) (addr + 4)).toNat
  let p := (ramReadU32 (M r t) (addr + 8)).toNat
  (kind = 3 ∨ kind = 4) ∧ Transport.bootPipe KernelLinkMap.pinned r.state t p

/-- Slot 0 is `service` and slot 2 is `core`; flag bit `2` is the kernel close-on-exec flag.
A descriptor whose open-file number was freed and reused for a newly allocated object is
deliberately not constrained. -/
structure LivePolicy (r : KernelRun) (t : Nat) : Prop where
  valid : ∀ s, Transport.live KernelLinkMap.pinned (r.state t) s → FdValidTable (M r t) s
  net : ∀ s, Transport.live KernelLinkMap.pinned (r.state t) s → s ≠ 0 → canNet (M r t) s = 0
  roles : ∀ s, Transport.live KernelLinkMap.pinned (r.state t) s → s = 0 ∨ s = 2 →
    canFs (M r t) s = 0 ∧ canFork (M r t) s = 0
  pipes : ∀ s, Transport.live KernelLinkMap.pinned (r.state t) s → ∀ fd d wr,
    fdOfile (M r t) s fd = (Pipes.object d wr).val + 1 →
    BootObject r t (fdOfile (M r t) s fd) →
    s = Pipes.actor d wr ∧ fdFlags (M r t) s fd &&& 2#8 ≠ 0#8

end Harness.Spec.Confinement
