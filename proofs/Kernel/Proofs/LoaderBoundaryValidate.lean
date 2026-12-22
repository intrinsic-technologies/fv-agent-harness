import Kernel.Proofs.LoaderBoundaryValidationFrame
import Kernel.Proofs.RoleLoaderPrepare

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.LoaderBoundary
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a b c : PlatformState} {x y : View} {m n : Ram} {i k : Nat}
  {reg : Regs} {J : Addr → UInt8 → Prop}

theorem Launch.data (pre : Launch w a x y) (code : Immutable x.ram)
    (mem : Registry.BootMemory x.ram) (fs : FsRun.BootState w x.ram)
    (pres : Direct.Present y.ram) : RoleLoader.RoleData w 0 y.ram :=
  RoleLoader.role_data pre.inputs.toLoaderInputs (pre.code code) (pre.memory mem)
    (pre.fs fs pres) pres

def ServiceValidate (w : InitialWorld) (a : PlatformState) (x z : View) : Prop :=
  ∃ y, Launch w a x y ∧ RoleLoader.Validating w .service y z ∧ RoleLoader.RoleData w 1 z.ram

end Kernel.Proofs.Direct.LoaderBoundary
