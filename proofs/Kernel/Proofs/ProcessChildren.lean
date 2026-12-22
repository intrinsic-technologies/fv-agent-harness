import Kernel.Proofs.ProcessFilesForkPhysical

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World Kernel.Spec.Execution
open Kernel.Spec.Statement Kernel.Spec.Guarantees
set_option autoImplicit false

def CopyAtIssue : Prop :=
  ∀ {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState}
    {p : Fin 16} {j : Nat}, Booted pin w e b → CoveredPrefix e sig b (j+1) →
    ProcessView.Call pin (traceWith e sig b) p j → ProcessView.nr (traceWith e sig b) j = 22 →
    Copyable (traceWith e sig b j).cpu.external

end Kernel.Proofs.Direct.ProcessFiles
