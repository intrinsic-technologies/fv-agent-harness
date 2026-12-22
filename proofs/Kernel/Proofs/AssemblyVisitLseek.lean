import Kernel.Proofs.AssemblyVisitSeek
import Kernel.Proofs.RoleLoaderDebugProtected
import Kernel.Proofs.AssemblyServiceRows

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.DenialVisit
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.Assembly Kernel.Proofs.Direct.Assembly.Slice
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 380000

theorem debugProtection {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b : PlatformState} (hb : Booted pin w e b) : DebugProtection w e sig b := by
  intro k a i actual db entry pre
  exact debugDeliveryProtected hb actual db entry pre

end Kernel.Proofs.Direct.NetRun.DenialVisit
