import Kernel.Proofs.BootContinuationFlag
import Kernel.Proofs.BootContinuationOutput
import Kernel.Proofs.ColdGuardPagingNicProbe
import Kernel.Proofs.NicExecOffline

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {s : GrubBoot.State} {source e : PlatformEnv}
  {start model b c : PlatformState} {sig : SignalSchedule} {i n : Nat} {o : StepObs} {r : Regs}

theorem NicExec.ShutdownStep.modelReplay (h : NicExec.ShutdownStep w e sig i b c o) :
    BootPair.ModelReplay w e sig i b := by
  rcases h with stop | read
  · exact stop.modelReplay
  · exact read.modelReplay

end Kernel.Proofs.Direct
