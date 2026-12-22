import Kernel.Proofs.NanoTimeRequest
import Kernel.Proofs.HighCertPauses

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NanoTime.Sys
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {x y : View} {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
variable {i n : Nat} {b₀ b : PlatformState} {Q : View → Prop}
variable {J : Addr → UInt8 → Prop}

abbrev JournalTrace (J : Addr → UInt8 → Prop) (w : InitialWorld)
    (e : PlatformEnv) (sig : SignalSchedule) := HighCert.Trace (fun _ => False) J w e sig

theorem noDmaReads : HighCert.Policy e sig (JournalTrace J w e sig) (fun _ => False)
    (fun _ _ => True) :=
  Direct.HighCert.Policy.none

end Kernel.Proofs.Direct.SlotModel.NanoTime.Sys
