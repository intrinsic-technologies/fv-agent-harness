import Kernel.Proofs.ScheduleRunParkDispatchJournal
import Kernel.Proofs.ScheduleRunParkScanTrace

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open SlotModel.SysTransition (Retry RetryControl AtRetryHandler procWord)
open SlotModel.FaultDispatch (RetryAway)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 440000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {x b a c : PlatformState} {k first n : Nat} {i : Fin 16} {sp ret : Addr}
  {u : Option (Fin 16)} {idle flag : Bool} {o : StepObs}

theorem parkRetryControl (s : ScanLog.TrapTick ParkDispatchBytes w e sig k a c o) :
    Registry.PC.protect (RetryControl w e sig) k a c o := by
  have hit := SlotModel.Trap.MxControl.protect s.control
  exact ⟨⟨⟨hit.1.1.1,hit.1.1.2.1,hit.1.1.2.2.mono fun _ hp => .inl hp⟩,hit.1.2⟩,hit.2⟩

theorem parkDispatchScan (s : ScanLog.TrapTick ParkDispatchBytes w e sig k a c o) :
    ParkScanTick w e sig none k a c o := by
  have hit := SlotModel.Trap.MxControl.protect s.control
  refine .inl ⟨⟨⟨⟨⟨hit.1.1.1,hit.1.1.2.1,hit.1.1.2.2.mono fun _ hp => .inr hp⟩,
    hit.1.2⟩,s.control.1.2⟩,hit.2⟩,s.rx,?_⟩
  exact s.stores.imp id fun mem => mem.mono (fun _ hp => .inr hp)

end Kernel.Proofs.Direct.RunGuardCold
