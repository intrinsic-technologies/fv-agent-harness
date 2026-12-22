import Kernel.Proofs.LoaderBoundaryRoleWrites
import Kernel.Proofs.LoaderBoundaryLoadFrame

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.LoaderBoundary
open X86 X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c : PlatformState} {x y : View} {i : Nat} {r : RoleLoader.Role}

def RoleValidation (w : InitialWorld) (r : RoleLoader.Role) (x y : View) : Prop :=
  RoleLoader.Validating w r x y ∧ RoleLoader.RoleData w (r.slot.val+1) y.ram

end Kernel.Proofs.Direct.LoaderBoundary
