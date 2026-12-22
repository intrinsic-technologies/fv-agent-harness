import Kernel.Proofs.ScheduleRunParkWakeFacts
import Kernel.Proofs.ScheduleRunWake
import Kernel.Proofs.PrepCleanupSwitch
import Kernel.Proofs.TrapMxcsrTransport

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open SlotModel (Ready DataKept)
open SlotModel.Trap (MxControl Segments Caches followMxControl)
open SlotModel.Schedule (Rechecked roundSlot retry_rax stateWord ip2085ea wakeOp wake_guard
  wake_eval wake_before wake_outside wakeRam WakeOutside wake_role wake_free)
open SlotModel.FaultDispatch.PrepCleanup (richPausesAt pauseKept trapIssueFrame)
open Registry.PC.Journal (kept kept_input)
open ProcessRun (fieldAddr RoleStep)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 380000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {u : Option (Fin 16)} {ret : Addr}
  {k first n : Nat} {v : Fin 16} {o : StepObs} {idle : Bool}

namespace ParkWake

theorem journal (hit : MxControl kept w e sig k x y o) : Tick w e sig k x y o := by
  have step := MxControl.protect hit
  have fr := step.1.1.2.2
  exact ⟨step.1.1.1,step.1.2,step.1.1.2.1,RoleStep.frame (fr.mono fun _ hp => .inl hp),
    fr.mono (fun _ hp => .inr hp),step.2⟩

end ParkWake

end Kernel.Proofs.Direct.RunGuardCold
