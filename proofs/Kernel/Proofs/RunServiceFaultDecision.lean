import Kernel.Proofs.RunServiceCleanup
import Kernel.Proofs.AssemblySliceFaultDecision

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y c : PlatformState} {k l total : Nat} {i : Fin 16} {o : StepObs}

theorem RunService.GuardedCpu.control {P : Addr → Prop} (hw : valid w)
    (s : SlotModel.SysTransition.ControlStep P w e sig k x y o) :
    RunService.GuardedCpu w e sig k x y o :=
  ⟨SlotModel.FaultDispatch.CleanupStep.quietCpu (SlotModel.FaultDispatch.CleanupStep.trap s.1.1),
    .trap hw s.1.1,s.1.1.replays,s.1.2.1.skip.flag⟩

theorem RunGuardCold.FaultDecision.device
    (h : RunGuardCold.FaultDecision w e sig b k x y i total l c)
    (p : Assembly.Here w e sig b (k+1) y)
    (src : Assembly.Slice.LaterUser w e sig b k x i)
    (tr : UserRun.Transition w e sig b k x i y o)
    (guarded : Span e sig (RunService.GuardedCpu w e sig) (k+1) y l c)
    (fr : Frame RunService.DriverWord y.cpu.external c.cpu.external) :
    Assembly.Device w e sig b l c := by
  have _ := h.actual
  obtain ⟨dev,reg⟩ := src.user.system.device.transition p.boot tr src.registered
  exact (dev.guarded p.boot p.covered guarded fr reg).1

end Kernel.Proofs.Direct
