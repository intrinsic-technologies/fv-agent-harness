import Kernel.Proofs.ProcessFilesHandlers

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles
open X86.Machine Kernel.Spec.Platform Kernel.Spec.World Kernel.Spec.Execution
set_option autoImplicit false

def RemoveHandler (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) : Prop :=
  EffectFor w e sig b 14 ∧ WordsFor w e sig b 14

end Kernel.Proofs.Direct.ProcessFiles
