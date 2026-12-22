import Kernel.Proofs.RegistryLoading
import Kernel.Proofs.NicExecStack
import Kernel.Proofs.NicBarSetup
import Kernel.Proofs.LiveRoundTrip
import Kernel.Proofs.Device

namespace Kernel.Proofs.Registry

open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Execution
open Kernel.Spec.World (InitialWorld)
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Direct
open scoped X86.Machine.Hardware
set_option autoImplicit false

variable {m n : Ram} {p dest ret stack : Addr} {count i : Nat}
  {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {o r : StepObs}
  {b c d : PlatformState} {x y z : View} {rs : Regs}

theorem loading_input (hp : loadingBytes p) : Inputs p := by
  have := loading_bounds hp
  unfold Inputs Workspace inData
  omega

end Kernel.Proofs.Registry
