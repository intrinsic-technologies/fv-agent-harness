import Kernel.Proofs.ProcessSetupReady

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSetup
open X86.Machine Kernel.Spec Kernel.Spec.World Kernel.Spec.Platform
open Kernel.Spec.Execution Kernel.Spec.Guarantees
set_option autoImplicit false

def FirstMkdir : Prop :=
  ∀ {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState} {k j t : Nat},
    Booted pin w e b → FirstUser (traceWith e sig b) k → CoveredPrefix e sig b t →
    k ≤ j → ProcessView.Call pin (traceWith e sig b) 1 j →
    (traceWith e sig b j).cpu.GPR[0] = 12 →
    (traceWith e sig b j).cpu.GPR[7] = 0x10002c0d0 →
    (traceWith e sig b j).cpu.GPR[6] = 493 →
    ProcessView.BytesAt (traceWith e sig b j) 1 0x10002c0d0 [47,119,111,114,107,47,98,105,110,0] →
    SetupReady (traceWith e sig b j) → ProcessView.Files.Applied (traceWith e sig b) j t →
    (traceWith e sig b t).cpu.GPR[0] = 0 ∨ (traceWith e sig b t).cpu.GPR[0] = -17

end Kernel.Proofs.Direct.ProcessSetup
