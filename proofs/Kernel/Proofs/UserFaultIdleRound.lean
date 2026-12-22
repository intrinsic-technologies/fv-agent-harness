import Kernel.Proofs.UserFaultCheckedRound
import Kernel.Proofs.ScheduleRunWaitingTrap
import Kernel.Proofs.UserFaultRolesCut

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FaultDispatch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open SlotModel.Schedule (RoundEntry scanFirst roundCost OutsideScan Tried)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 330000
set_option pp.structureInstances false

theorem IdleControl.checked {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {base a c : PlatformState} {j : Nat} {o : StepObs} (h : IdleControl w e sig j a c o) :
    Assembly.Slice.CheckedTick w e sig base j a c o :=
  dispatchCheckedTick h.1.1.1 h.1.2

theorem IdleControl.roles {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {a c : PlatformState} {j : Nat} {o : StepObs} (h : IdleControl w e sig j a c o) :
    Frame ProcessRun.RoleBytes a.cpu.external c.cpu.external ∧ Registry.PC.skip a :=
  ⟨h.1.1.2.2.mono fun _ hp => .inl hp,h.2⟩

end Kernel.Proofs.Direct.SlotModel.FaultDispatch
