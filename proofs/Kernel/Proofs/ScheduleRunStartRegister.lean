import Kernel.Proofs.ScheduleRunStartup
import Kernel.Proofs.EgressRunRegisterKernel

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Schedule
open Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Execution Kernel.Spec.World
set_option autoImplicit false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a c : PlatformState} {k : Nat} {o : StepObs}

theorem StartCheck.register (s : StartCheck w e sig k a c o) :
    EgressRun.RegisterStep e sig k a c o := by
  rcases s.launch with kernel | ctrl
  · exact .kernel kernel
  refine ⟨?_,RunService.cpu_frame s.log ?_⟩
  · rw [ctrl.live.quiet.2.2]
    intro _ hit
    contradiction
  · rw [ctrl.stores]
    intro _ _ hit
    contradiction

end Kernel.Proofs.Direct.Schedule
