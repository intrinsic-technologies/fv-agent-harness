import Kernel.Proofs.EgressRunRegisterTrap
import Kernel.Proofs.SlotModelSelected
import Kernel.Proofs.SysTransitionNullPlan
import Kernel.Proofs.EgressRunRegisterKernel

namespace Kernel.Proofs.Direct.EgressRun
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Proofs.Checked.Ena
open Kernel.Spec.Guarantees.Definitions

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {k : Nat} {x y : PlatformState} {o : StepObs} {i : Fin 16} {f : Addr}

private theorem leave (s : BusStep e (raiseSignal (sig k) x)
    (SysTransition.leave (input e (raiseSignal (sig k) x))))
    (empty : o.mmioWrites = []) : RegisterStep e sig k x y o := by
  refine ⟨?_,_,s.ram,?_⟩
  · rw [empty]
    intro _ mem
    contradiction
  · change Frame NicBar.ConfigBytes x.cpu.external (raiseSignal (sig k) x).cpu.external
    rw [(raised_fields _ _).2.2.2.2.1]
    exact .refl _

variable [Kernel.Proofs.NetworkConfig]

theorem RegisterStep.sysret (s : SlotModel.ReturnStep w e sig i f k x y o) :
    RegisterStep e sig k x y o := by
  cases s with
  | pause p => exact .kernel (w := w) (.inl p)
  | sysret _ q => exact leave q.bus q.tracked.quiet.2.2

theorem RegisterStep.nullSysret (s : SysTransition.FromTrap.ResumeStep w e sig i f k x y o) :
    RegisterStep e sig k x y o := by
  cases s with
  | pause p => exact .trap (w := w) (.inl p)
  | sysret _ q => exact leave q.bus q.tracked.quiet.2.2

theorem RegisterStep.exit (s : SlotModel.ExitStep w e sig i f k x y o) :
    RegisterStep e sig k x y o :=
  s.elim RegisterStep.kernel RegisterStep.sysret

end Kernel.Proofs.Direct.EgressRun
