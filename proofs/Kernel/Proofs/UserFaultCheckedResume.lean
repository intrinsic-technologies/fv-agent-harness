import Kernel.Proofs.UserFaultAfterScan
import Kernel.Proofs.AssemblySliceCost
import Kernel.Proofs.KeyAfterTrapLanding
import Kernel.Proofs.UserFaultAssembly

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FaultDispatch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.PageTable Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.UserRun (Prior UserMemory)
open Kernel.Proofs.Direct.UserFault (Hardware)
open Kernel.Proofs.Direct.SlotModel.ProcessRun (exitStatus)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 330000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k l j n : Nat}
  {base a b c x y d u : PlatformState} {i : Fin 16} {v : Int} {hv : Hardware v}
  {o : StepObs}

theorem dispatchCheckedTick (h : Trap.Checked w e sig k b c o) (pc : RunControl b) :
    Assembly.Slice.CheckedTick w e sig base k b c o :=
  ⟨dispatchTick h pc,KeyHandoff.trap_checked h⟩

end Kernel.Proofs.Direct.SlotModel.FaultDispatch
