import Kernel.Proofs.RunServiceAcq
import Kernel.Proofs.UserRunIssued

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunService
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open RunSecurity SlotModel.TrapLanding
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {I : Invariant} {e : PlatformEnv} {sig : SignalSchedule} {w : InitialWorld}
  {b x d : PlatformState} {k h n : Nat} {i : Fin 16} {ip : Addr}

structure AtCall (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (h k : Nat) (x : PlatformState) (i : Fin 16)
    (n : Nat) (ip : Addr) (d : PlatformState) : Prop where
  cpu : UserRun.Issued w e sig b k x i n ip d
  service : Marked e sig b h (k+1) d
  cover : CoveredPrefix e sig b (k+1)

end Kernel.Proofs.Direct.RunService
