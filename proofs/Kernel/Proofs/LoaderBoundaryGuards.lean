import Kernel.Proofs.LoaderBoundaryGuardRule

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.LoaderBoundary
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open SlotModel.SysTransition
open Direct.LoaderBoundary (AvoidCert)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

boundary_protect logFirstPush
boundary_protect logSaveRsp
boundary_protect logPivot
boundary_protect logLoadRsp
boundary_protect logPushHeader
boundary_protect logHeader
boundary_protect logLow
boundary_protect logHigh
boundary_protect logEntry

boundary_protect logActive
boundary_protect logSaveArgs
boundary_protect logCallSave
boundary_protect logCallTarget

boundary_protect logSavePrologue
boundary_protect logCopyWord
boundary_protect logSaveReturn
boundary_protect logSaveFrame

boundary_protect logTarget
boundary_protect logOrigin

variable {i : Fin 16} {x : View} {s : TraceStates} {j : Nat} {ip : Addr}

end Kernel.Proofs.Direct.SlotModel.LoaderBoundary
