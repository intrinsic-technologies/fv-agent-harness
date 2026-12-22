import Kernel.Proofs.AssemblyQueueDispatch
import Kernel.Proofs.FamilyVmPhysQueue
import Kernel.Proofs.ProcessRunKillQueueAll
import Kernel.Proofs.UserFaultQueueTrap
import Kernel.Proofs.NicAdminChdirQueue
import Kernel.Proofs.VisitTxSendRestore
import Kernel.Proofs.AssemblyQueueFirst
import Kernel.Proofs.AssemblyQueueLanding

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.DenialVisit
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.Assembly Kernel.Proofs.Direct.Assembly.Slice
open RunGuardCold (ParkLocal finishScanQueue)
open SlotModel.SysTransition (IssuedCall)
open BootPair (VisitAt)
open DeferredTx (Retained)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 390000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {k t : Nat}

def seenQueuePoll : Invariant := fun w e sig b k x =>
  queuePoll w e sig b k x ∧ ∃ j ≤ k, (traceWith e sig b j).cpu.CPL = 3

end Kernel.Proofs.Direct.NetRun.DenialVisit
