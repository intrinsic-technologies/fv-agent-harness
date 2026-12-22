import Kernel.Proofs.ScheduleRunParkWakePair
import Kernel.Proofs.ScheduleRunParkRescan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open Assembly.Slice (CheckedRest RestCosted ScanStop)
open SlotModel.Schedule (roundSlot retryWrite wakeRam Rechecked retryCheckCost stateWord
  RetryFrame scanTop scanFirst AtPop OutsideScan Tried RoundEntry)
open SlotModel.SysTransition (slotNum procWord)
open SlotModel.FaultDispatch (idle_scan)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 410000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y a z : PlatformState} {u : Option (Fin 16)} {ret : Addr}
  {k j l m first n : Nat} {idle flag : Bool} {i : Fin 16}

def ParkCut (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b x : PlatformState) (V : Resume.Post) : Resume.Post := fun t c =>
  V t c ∨ ∃ u ret idle first v, ParkFacts w e sig b u ret false t c ∧
    alive c ≤ alive x ∧ stateWord c.cpu.external v = 1 ∧ AtPop idle first ret (slotNum v) (view c)

end Kernel.Proofs.Direct.RunGuardCold
