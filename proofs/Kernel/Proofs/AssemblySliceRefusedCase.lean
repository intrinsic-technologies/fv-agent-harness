import Kernel.Proofs.SysTransitionCheckedRefusal
import Kernel.Proofs.RunGuardAnswerPick

namespace Kernel.Proofs.Direct.Assembly.Slice
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open SlotModel.SysTransition (IssuedCall)
open RunGuardCold (AnswerPost)

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 320000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b : PlatformState} {k n : Nat} {i : Fin 16} {ip : Addr}

def Refused (r : Nat) (s : TraceStates) (k : Nat) : Prop :=
  37 ≤ r ∨ ((r = 34 ∨ r = 35) ∨ r = 36) ∧ ¬ Transport.service KernelLinkMap.pinned s k

end Kernel.Proofs.Direct.Assembly.Slice
