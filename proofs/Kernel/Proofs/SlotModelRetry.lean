import Kernel.Proofs.SlotModelTrapGuard
import Kernel.Proofs.SlotModelRetrySafe
import Kernel.Proofs.RunServiceMarked
import Kernel.Proofs.EgressRunRegisterTrap

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Direct.Schedule
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k j h : Nat}
  {a b c : PlatformState} {i : Fin 16} {ret : Addr} {x y z : View} {r : Ram}

def DispatchFrame (x : View) (r : Ram) :=
  Frame (fun p => Inputs p ∧ ¬ Window (x.regs[4].toNat-8) 8 p) x.ram r

omit [Kernel.Proofs.NetworkConfig] in
theorem DispatchFrame.counters (fr : DispatchFrame x r) (call : Caller i ret x) :
    Frame RunService.CounterBytes x.ram r := by
  intro p hp
  refine fr p ⟨RunService.counter_input hp,?_⟩
  have := call.lo
  unfold RunService.CounterBytes Window at hp
  unfold Window
  omega

abbrev RetryStep := Trap.Guarded RetryBytes

theorem RetryStep.checked {o : StepObs} (h : RetryStep w e sig k a c o) :
    Trap.Checked w e sig k a c o := h.1

theorem RetryStep.guards {o : StepObs} (h : RetryStep w e sig k a c o) :
    Frame GuardBytes a.cpu.external c.cpu.external :=
  h.2.2.mono fun _ hp => .inl (.inl hp)

theorem RetryStep.tf {o : StepObs} (h : RetryStep w e sig k a c o) (i : Fin 16) :
    Frame (Window (procTF i).toNat 176) a.cpu.external c.cpu.external :=
  h.2.2.mono fun _ hp => RetryBytes.tf i hp

end Kernel.Proofs.Direct.SlotModel.SysTransition
