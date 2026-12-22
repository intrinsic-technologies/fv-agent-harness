import Kernel.Proofs.ProcessOutVector
import Kernel.Proofs.RunGuardFreshBlocked

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open SlotModel.SysTransition (IssuedCall)
set_option autoImplicit false

def WriteReply : Prop :=
  ∀ {w e sig b j i n ip l t}, PhysicalEntry LiveQueueVisits w e sig b j i →
    IssuedCall w e sig b j i n ip →
    RunGuardCold.Fresh.Replied w e sig b j i ip l (traceWith e sig b l) →
    Assembly.Slice.RetryNumber (regRax (traceWith e sig b j).cpu) →
    j+1+1 ≤ l → l ≤ t → Between (traceWith e sig b) (j+1) l → Cut w e sig b j i t

end Kernel.Proofs.Direct.ProcessOutside
