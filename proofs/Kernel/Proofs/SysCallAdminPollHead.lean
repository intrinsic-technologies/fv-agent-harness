import Kernel.Proofs.FlowCertAdminPublish
import Kernel.Proofs.Loop

namespace Kernel.Proofs.Direct.SlotModel.NetRun.Admin
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat}
  {b : PlatformState} {z : View} {h : Nat}

theorem ownerEa {x : View} (r12 : x.regs[12] = bump (Kernel.Proofs.Direct.NicAdmin.slot h) + 3) :
    x.ea (.sib 12 none 0 .none) 5 = bump (Kernel.Proofs.Direct.NicAdmin.slot h) + 3 := by
  direct_regs [r12]

end Kernel.Proofs.Direct.SlotModel.NetRun.Admin
