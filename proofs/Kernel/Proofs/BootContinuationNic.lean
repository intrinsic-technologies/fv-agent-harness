import Kernel.Proofs.BootContinuationPrefix
import Kernel.Proofs.NicExecLive
import Kernel.Proofs.NicExecStack

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {i n : Nat} {b c model : PlatformState} {o : StepObs} {Q : View → Prop}

theorem NicExec.Quiet.modelReplay (h : NicExec.Quiet w e sig i b c o) :
    BootPair.ModelReplay w e sig i b := by
  cases h with
  | issue site step => exact BootPair.ModelReplay.ordinary site step
  | enter _ trip => exact (BootPair.ModelReplay.liveInterrupt trip).1
  | leave trip => exact (BootPair.ModelReplay.liveInterrupt trip).2

end Kernel.Proofs.Direct
