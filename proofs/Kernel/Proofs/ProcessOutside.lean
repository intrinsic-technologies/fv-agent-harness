import Kernel.Proofs.ProcessFilesStores

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Execution Kernel.Spec.Guarantees Kernel.Spec.Statement
set_option autoImplicit false

def OutsideUpdates : Prop :=
  ∀ {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState} {t : Nat},
    Booted pin w e b → CoveredPrefix e sig b t →
    ∀ k m, FirstUser (traceWith e sig b) k → k + m ≤ t →
      Update (traceWith e sig b k).cpu.external (traceWith e sig b (k + m)).cpu.external

end Kernel.Proofs.Direct.ProcessFiles
