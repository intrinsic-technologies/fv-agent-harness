import Kernel.Proofs.ProcessFilesClosePhysical

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessDescriptors
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
set_option autoImplicit false

def CloseApplied : Prop :=
  ∀ {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState}
    {i : Fin 16} {j t : Nat},
    Booted pin w e b → CoveredPrefix e sig b t → ProcessView.Call pin (traceWith e sig b) i j →
    (traceWith e sig b j).cpu.GPR[0].toNat = 5 →
    ProcessView.Files.Applied (traceWith e sig b) j t →
    ∀ d : Fin 32,
      ramReadU16 (traceWith e sig b t).cpu.external (Transport.fdAddr ProcessView.link i d) =
        if d.val = (traceWith e sig b j).cpu.GPR[7].toNat then 0
        else ramReadU16 (traceWith e sig b j).cpu.external (Transport.fdAddr ProcessView.link i d)

end Kernel.Proofs.Direct.ProcessDescriptors
