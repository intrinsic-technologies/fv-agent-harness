import Kernel.Proofs.FlowCertRss
import Kernel.Proofs.FlowCertGuardBridge
import Kernel.Proofs.FlowCertQueuePayload
import Kernel.Proofs.FlowCertAdminScheduled

namespace Kernel.Proofs.Direct.FlowCert
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

variable {w : InitialWorld} {e : PlatformEnv} {b : PlatformState}
variable {sig : SignalSchedule} {i : Nat}

theorem RssZero.frame {m n : Ram} (h : RssZero m) (f : Frame AdminInput m n) : RssZero n :=
  fun j hj => (f _ (queueInput hj)).trans (h j hj)

end Kernel.Proofs.Direct.FlowCert
