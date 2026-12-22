import Kernel.Proofs.ProcessPipeVectorRowsHeader
import Kernel.Proofs.ProcessPipeVectorPark
import Kernel.Proofs.ProcessPipeCallPark
import Kernel.Proofs.ProcessFilesReadResult
import Kernel.Proofs.AssemblyPipeEffects

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ChildRow
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel
open Kernel.Proofs.Direct.SlotModel.SysTransition
open Kernel.Proofs.Direct.SlotModel.VectorIO (SegCheck)
open Kernel.Proofs.Direct.SlotModel.Schedule (roundSlot retrySp)
open Kernel.Proofs.Direct.NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open Kernel.Proofs.Direct.ProcessPipeVector.Rows
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
set_option backward.isDefEq.lazyWhnfCore true

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a b x : PlatformState} {j n k : Nat} {i : Fin 16} {ip : Addr}

abbrev ReadEdges (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (i : Fin 16) (j : Nat) (a : PlatformState) : Check :=
  Wide.Checks true w e sig (i ≠ 0) (SlotModel.UserCopy.Bulk.slotStores true i)
    i (view a) false j a

end Kernel.Proofs.Direct.ChildRow
