import Kernel.Spec.Guarantees.ProcessView.Files
import Kernel.Proofs.World

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessDescriptors
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World Kernel.Spec.Statement
open Kernel.Spec.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
set_option autoImplicit false

def DescriptorResume : Prop :=
  ∀ {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState} {j t l : Nat},
    Booted pin w e b → CoveredPrefix e sig b l → Call pin (traceWith e sig b) 1 j →
    nr (traceWith e sig b) j ∈ [4,5] → Files.Applied (traceWith e sig b) j t →
    Next (traceWith e sig b) 1 j l → t < l →
    ∀ d : Fin 32, ramReadU16 (traceWith e sig b l).cpu.external (Transport.fdAddr link 1 d) =
      ramReadU16 (traceWith e sig b t).cpu.external (Transport.fdAddr link 1 d)

end Kernel.Proofs.Direct.ProcessDescriptors
