import Kernel.Proofs.AssemblyPark
import Kernel.Proofs.RunGuardAnswerPick
import Kernel.Proofs.AssemblySliceLayoutCursors
import Kernel.Proofs.ScheduleRunRetryPlan
import Kernel.Proofs.RunGuardRecurringSelf
import Kernel.Proofs.RunGuardAnswerSweep
import Kernel.Proofs.RunGuardAnswerRoute

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open Assembly.Slice (CheckedTick Costed UserResources familyPoll)
open BootPair (VisitAt)
open SlotModel.Schedule (stateWord roundSlot)
open SlotModel.SysTransition (procWord CanResume)
open SlotModel.ProcessRun (releaseCost)
open Schedule (Logged)
open SlotModel (KernelChecked)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 450000
set_option pp.structureInstances false

def ParkPrefix (first n : Nat) (m : Ram) : Prop :=
  ∀ j < n, stateWord m (roundSlot first j) ≠ 1

def ParkNext (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b x : PlatformState) (n : Nat) : Resume.Post := fun l y =>
  VisitAt w e sig b (familyPoll w e sig b) l y ∨
    ∃ u ret idle first d flag, ParkEntry w e sig b u ret idle first d flag l y ∧
      ParkPrefix first d y.cpu.external ∧
      (alive y < alive x ∨ (alive y ≤ alive x ∧ n < d))

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x : PlatformState} {u : Option (Fin 16)} {ret : Addr} {idle flag : Bool}
  {first n k : Nat}

end Kernel.Proofs.Direct.RunGuardCold
