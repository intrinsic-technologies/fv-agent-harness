import Kernel.Proofs.ProcessSetupReady

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSetup
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World Kernel.Spec.Guarantees Kernel.Spec.Execution
set_option autoImplicit false

def ReadyAtFirstCall : Prop :=
  ∀ {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState} {k j : Nat},
    Booted pin w e b → FirstUser (traceWith e sig b) k → CoveredPrefix e sig b j →
    k ≤ j → ProcessView.Call pin (traceWith e sig b) 1 j →
    (∀ h, k ≤ h → h < j → ¬ ProcessView.Call pin (traceWith e sig b) 1 h) →
    SetupReady (traceWith e sig b j)

end Kernel.Proofs.Direct.ProcessSetup
