import Kernel.Proofs.ProcessFilesReplies
import Kernel.Proofs.ProcessFileRegular

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles
open Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World Kernel.Spec.Execution Kernel.Spec.Statement
set_option autoImplicit false

theorem FileAtCall.regular {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b : PlatformState} (typed : FileAtCall w e sig b) : RegularAtCall w e sig b := by
  intro i j o u hb cov call held kind
  exact ((typed hb cov call held).1 kind).1

end Kernel.Proofs.Direct.ProcessFiles
