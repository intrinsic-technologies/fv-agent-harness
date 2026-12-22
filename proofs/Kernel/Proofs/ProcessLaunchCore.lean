import Kernel.Proofs.ProcessLaunchKeep
import Kernel.Proofs.ProcessLaunchVisit

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessLaunch
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false

def CoreLaunch : Prop :=
  ∀ {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b : PlatformState} {k n : Nat},
    Booted pin w e b → FirstUser (traceWith e sig b) k → CoveredPrefix e sig b (k+n) →
    let s := traceWith e sig b
    ProcessView.InitialWindow (s k).cpu.external 2 w.elfController ∧
    ProcessView.Loaded (s k).cpu.external 2 w.elfController ∧
    ∀ t ≤ k+n, ProcessView.FirstVisit s 2 t →
      ProcessView.Fresh (s t) (BitVec.ofNat 64 (Elf.elfEntry w.elfController)) 0x103feffc0 ∧
      ProcessView.Unchanged 2 (s k) (s t) ∧
      ProcessView.InitialWindow (s t).cpu.external 2 w.elfController ∧
      ProcessView.Loaded (s t).cpu.external 2 w.elfController

end Kernel.Proofs.Direct.ProcessLaunch
