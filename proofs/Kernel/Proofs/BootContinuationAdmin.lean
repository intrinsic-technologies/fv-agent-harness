import Kernel.Proofs.NicExecAdmin
import Kernel.Proofs.BootContinuationGuarded
import Kernel.Proofs.BootContinuationNicCheck

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Checked.Ena
open scoped Kernel.Proofs.Direct.Service
openEnaInternals
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {model b c : PlatformState} {i j : Nat} {o : StepObs}

theorem NicExec.AdminCheck.modelReplay (h : NicExec.AdminCheck w e sig i b c o) :
    BootPair.ModelReplay w e sig i b := by
  rcases h with flow | bar | call
  · exact flow.modelReplay
  · exact bar.modelReplay
  · exact call.modelReplay

end Kernel.Proofs.Direct
