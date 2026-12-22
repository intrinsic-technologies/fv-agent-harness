import Kernel.Proofs.SysTransitionStoreTick
import Kernel.Proofs.AssemblyPark

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {k l n : Nat} {a c base : PlatformState} {o : StepObs} {R : Resume.Post}

def ParkRich (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (base : PlatformState) : Check := fun k a c o =>
  Assembly.Slice.CheckedTick w e sig base k a c o ∧ ParkStep w e sig base k a c o

theorem ParkRich.tick (h : ParkRich w e sig base k a c o) :
    RunGuardCold.ParkTick w e sig base k a c o :=
  ⟨h.1,h.2.rest,h.2.roles,h.2.skip,h.2.cpu,h.2.channel⟩

theorem ParkRich.mxcsr (path : Span e sig (ParkRich w e sig base) k a l c)
    (v : FxState.ValidMXCSR a.cpu.MXCSR) : FxState.ValidMXCSR c.cpu.MXCSR :=
  path.fold (fun _ y => FxState.ValidMXCSR y.cpu.MXCSR) v fun _ _ _ _ prev _ h => h.2.mxcsr prev

end Kernel.Proofs.Direct.SlotModel.SysTransition
