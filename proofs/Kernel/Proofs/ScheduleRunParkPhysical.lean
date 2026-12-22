import Kernel.Proofs.ScheduleRunParkAdvance
import Kernel.Proofs.HighCopyIngressAfterReload

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open Assembly.Slice (CheckedRest ScanStop)
open SlotModel.SysTransition (RetryControl)
open SlotModel.FaultDispatch (protectedRetryDispatchMxPlan RetryRich)
open SlotModel.FaultDispatch.PrepCleanup (RootRich)
open RunIngress (PairedAll)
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
  {k j l m first n : Nat} {idle flag : Bool} {o : StepObs} {i : Fin 16}

theorem parkSwitchPaired (hit : Schedule.TrapSwitchCheck w e sig u k x y o) :
    PairedAll w e sig b k x y o := by
  apply PairedAll.any
  right
  exact .inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨u,hit⟩))))))

theorem parkRootPaired (hit : RootRich w e sig u k x y o) :
    PairedAll w e sig b k x y o := parkSwitchPaired hit.1.1.1

theorem ParkWake.paired (hit : ParkWake.Tick w e sig k x y o) :
    PairedAll w e sig b k x y o :=
  parkSwitchPaired (u := none) (.inl hit.1)

def FirstPick (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b x : PlatformState) (u : Option (Fin 16)) : Resume.Post := fun l y =>
  ScanStop w e sig b l y ∨ ∃ first v, ParkFacts w e sig b u 0x2070b2 false l y ∧
    alive y ≤ alive x ∧ stateWord y.cpu.external v = 1 ∧
    AtPop false first 0x2070b2 (slotNum v) (view y)

end Kernel.Proofs.Direct.RunGuardCold
