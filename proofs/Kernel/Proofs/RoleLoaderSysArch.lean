import Kernel.Proofs.SlotModelHistoryPid
import Kernel.Proofs.SlotModelHistoryPlan

namespace Kernel.Proofs.Direct.SlotModel.SysArch
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.Direct.SlotModel.SysTransition
open Direct.LoaderBoundary (AvoidCert)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false

slot_history Safe.routeArchPrctl
slot_history Safe.tail20847c

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {j k l n : Nat} {b a d : PlatformState} {p : Fin 16} {ip : Addr}
  {s : TraceStates} {x y z u : View}

end Kernel.Proofs.Direct.SlotModel.SysArch
