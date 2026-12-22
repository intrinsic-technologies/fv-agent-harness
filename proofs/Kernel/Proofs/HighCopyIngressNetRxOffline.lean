import Kernel.Proofs.RegistryPCJournalRule
import Kernel.Proofs.DwordCompareOffline
import Kernel.Proofs.NicBarNetTxPost
import Kernel.Proofs.FsSyscallAvoidFollow
import Kernel.Proofs.SlotModelHistoryPlan

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

namespace Kernel.Proofs.Registry.PC.Journal

registry_journal SlotModel.DwordCompare.rxOffline
end Kernel.Proofs.Registry.PC.Journal

namespace Kernel.Proofs.Direct.SlotModel.NetRow

section Run
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel.SysTransition
open Kernel.Proofs.Direct.SlotModel.DwordCompare (NetCall eio)
open Kernel.Proofs.Direct.ProcessRun (lm)

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b a : PlatformState}
  {j k : Nat} {ip : Addr} {u x y : View}

end Run

end Kernel.Proofs.Direct.SlotModel.NetRow
