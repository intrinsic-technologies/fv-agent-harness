import Kernel.Proofs.ProcessFilesHandlers
import Kernel.Proofs.ProcessForkWords

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles
open Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
set_option autoImplicit false

theorem forkWordsFor {w : InitialWorld} {e : PlatformEnv}
    {sig : Kernel.Spec.Execution.SignalSchedule} {b : PlatformState} :
    WordsFor w e sig b 22 := by
  intro i j n ip l ent call nr _ lt user
  exact forkWords ent call nr lt user

end Kernel.Proofs.Direct.ProcessFiles
