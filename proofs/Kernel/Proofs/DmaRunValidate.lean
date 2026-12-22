import Kernel.Proofs.DmaRunBootDevice
import Kernel.Proofs.LoaderBoundaryRoleCall
import Kernel.Proofs.LoaderBoundaryDma

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.DmaRun
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open LoaderBoundary (DmaTracked Joined Linked RoleWrites ServiceValidate RoleValidation)
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {k j : Nat} {r : Regs} {up : Bool} {J : Addr → UInt8 → Prop}

theorem BootDevice.tracked (pre : BootDevice e sig b up k x) (hb : Booted pin w e b)
    (path : Span e sig (DmaTracked J w e sig) k x j y)
    (fr : Frame RunService.CounterBytes x.cpu.external y.cpu.external) :
    BootDevice e sig b up j y :=
  pre.through hb path (fun q => ⟨q.1.2.quiet.2.2,q.2.1⟩) (fun q => q.2.2) fr

end Kernel.Proofs.Direct.DmaRun
