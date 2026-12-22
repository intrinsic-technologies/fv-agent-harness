import Kernel.Proofs.PipeRetryPlan
import Kernel.Proofs.PipeRetryEntry
import Kernel.Proofs.ProcessSwitchWakeVisit

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.PipeRetry
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.ProcessView hiding Frame
open RunGuardCold ProcessPipeCall ProcessSwitch
open SlotModel.Schedule (roundSlot)
open SlotModel.SysTransition (procWord)
open Kernel.Proofs.KernelObjects.Dispatch (kBlock)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 660000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x a : PlatformState} {u : Option Slot} {ret ip : Addr}
  {idle flag : Bool} {first n d t j k l m : Nat} {p : Rings.Pipe} {wr : Bool}

def Finished (s : TraceStates) (k j d l : Nat) (i : Slot) (p : Rings.Pipe) (wr : Bool) : Prop :=
  ∃ t r, d < t ∧ t < r ∧ r < l ∧ (s r).cpu.GPR[0] ≠ kBlock ∧
    AttemptEntry s i j t p ∧ AttemptPrefix s k i j t r p wr ∧
    AttemptReturn s i r l ∧ AttemptResult s k i j t r l p wr

end Kernel.Proofs.Direct.PipeRetry
