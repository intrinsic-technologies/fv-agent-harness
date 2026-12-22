import Kernel.Proofs.AssemblySliceCostRoot
import Kernel.Proofs.AssemblySliceCostRelease
import Kernel.Proofs.ProcessRunActiveExit
import Kernel.Proofs.AssemblySliceCostUnmap

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FaultDispatch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.ProcessRun (entryAddr)
open Kernel.Proofs.Direct.UserMap (cr3Addr current_iff)
open Kernel.Proofs.Direct.SlotModel.ProcessRun (ownsFp)
open Kernel.Proofs.Direct.Schedule (TrapSwitchReturn)
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat}
  {model b c d : PlatformState} {s i : Fin 16} {a : Addr} {x : View}

theorem CheckedCleanup.trap {o : StepObs}
    (h : Trap.Checked w e sig k b c o ∧ RunControl b) :
    CheckedCleanup w e sig model k b c o :=
  ⟨CleanupStep.trap h.1,(ControlledCleanup.trap h).tick,KeyHandoff.trap_checked h.1⟩

section
variable {start : PlatformState} {u : Addr}

end

end Kernel.Proofs.Direct.SlotModel.FaultDispatch
