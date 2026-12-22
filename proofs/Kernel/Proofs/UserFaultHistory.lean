import Kernel.Proofs.UserRunPrior
import Kernel.Proofs.UserRunTables

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FaultDispatch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.UserRun (Prior TableFrame UserMemory)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false
set_option pp.maxSteps 320

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k l : Nat}
  {i : Fin 16} {j : Fin 32} {b c : PlatformState}

structure History (sig : SignalSchedule) (l : Nat) (b c : PlatformState) : Prop where
  prior : Prior sig l c
  memory : UserMemory c.cpu.external
  tables : TableFrame b c

end Kernel.Proofs.Direct.SlotModel.FaultDispatch
