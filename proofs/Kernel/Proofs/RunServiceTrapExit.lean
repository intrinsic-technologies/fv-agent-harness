import Kernel.Proofs.SysTransitionTrapResume
import Kernel.Proofs.RunServiceResume

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunService
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open SlotModel.SysTransition (TrapExitStep FastResult FastSelection FaultSelection procWord CanResume)
open SysTransition.FromTrap (Context)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {e : PlatformEnv} {sig : SignalSchedule} {w : InitialWorld}
  {b x y : PlatformState} {k j h : Nat} {i : Fin 16} {f ret : Addr} {u : View} {o : StepObs}

theorem CpuDma.trapExit (s : TrapExitStep w e sig i f k x y o) : CpuDma e sig k x := by
  rcases s with t | r
  · exact .trap t
  · exact (DriverStep.resume r).cpu

end Kernel.Proofs.Direct.RunService
