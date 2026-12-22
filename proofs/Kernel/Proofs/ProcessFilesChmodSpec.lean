import Kernel.Proofs.ProcessFilesHandlers

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles
open Kernel.Spec.Platform Kernel.Spec.World Kernel.Spec.Execution
set_option autoImplicit false

def Chmod (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) : Prop :=
  EffectFor w e sig b 10 ∧ WordsFor w e sig b 10

end Kernel.Proofs.Direct.ProcessFiles
