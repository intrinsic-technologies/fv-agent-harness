import Kernel.Proofs.ScheduleRunStartupFrameBase
import Kernel.Proofs.RunServiceExit

namespace Kernel.Proofs.Direct.SlotModel.Schedule
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.Schedule
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {p : Addr}

theorem StartupBytes.driver (hp : RunService.DriverWord p) : StartupBytes p := by
  have := hp.range
  refine ⟨hp.input,?_,?_,?_⟩
  all_goals simp only [offStack,Window]; omega

theorem ChangeBytes.driver (i : Fin 16) (hp : RunService.DriverWord p) : ChangeBytes i p := by
  have := hp.range
  refine ⟨hp.input,?_,?_,?_,?_⟩
  · unfold Window; omega
  · unfold Window; omega
  · unfold Window; omega
  · unfold FxState.Save.region Window
    rw [FxState.slot_nat]
    omega

end Kernel.Proofs.Direct.SlotModel.Schedule
