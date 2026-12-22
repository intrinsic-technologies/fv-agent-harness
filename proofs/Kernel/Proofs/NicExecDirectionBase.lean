import Kernel.Proofs.EntryRestoreStringStart
import Kernel.Proofs.NicExecProtectedRoles
import Kernel.Proofs.LoaderBoundaryDirectionSites
import Kernel.Proofs.RegistryPCProbe

namespace Kernel.Proofs.Direct.LoaderBoundary.Direction
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

boundary_direction FlowCert.guardReturn
boundary_direction NicExec.guardRestore

boundary_direction NicExec.guardCallRoles
boundary_direction NicExec.guardResumeRoles

end Kernel.Proofs.Direct.LoaderBoundary.Direction
