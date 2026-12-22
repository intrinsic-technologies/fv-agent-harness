import Kernel.Proofs.ProcessFilesHandlers

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles.WriteLeaf
open Kernel.Spec.Execution Kernel.Spec.Platform Kernel.Spec.World
set_option autoImplicit false

def Contract (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) : Prop :=
  EffectFor w e sig b 1 ∧ WordsFor w e sig b 1

end Kernel.Proofs.Direct.ProcessFiles.WriteLeaf
