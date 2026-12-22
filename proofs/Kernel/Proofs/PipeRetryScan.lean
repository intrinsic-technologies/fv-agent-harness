import Kernel.Proofs.PipeRetrySelected

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.PipeRetry
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.ProcessView hiding Frame
open RunGuardCold ProcessPipeCall ProcessSwitch
open SlotModel.Schedule (roundSlot)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x : PlatformState} {u : Option Slot} {ret ip : Addr}
  {d m j k l : Nat} {p : Rings.Pipe} {wr : Bool} {i : Slot}

theorem Finished.earlier {s : TraceStates} (done : Finished s k j d l i p wr)
    (le : m ≤ d) : Finished s k j m l i p wr := by
  obtain ⟨t,r,dt,rest⟩ := done
  exact ⟨t,r,Nat.lt_of_le_of_lt le dt,rest⟩

end Kernel.Proofs.Direct.PipeRetry
