import Kernel.Proofs.ProcessRingsLogged

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World Kernel.Spec.Statement
open Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
set_option autoImplicit false

def ReleaseRows (e : PlatformEnv) (sig : SignalSchedule) (t : Nat)
    (a c : PlatformState) : Prop :=
  ∀ b, traceWith e sig b t = a → traceWith e sig b (t+1) = c → RowsAt e sig b t

end Kernel.Proofs.Direct.SlotModel.SysTransition
