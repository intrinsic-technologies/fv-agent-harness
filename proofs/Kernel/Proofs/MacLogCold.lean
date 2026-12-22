import Kernel.Proofs.MacLogHistory
import Kernel.Proofs.ColdTrace

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.MacLog
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Elf Kernel.Spec.PacketFilter
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c : PlatformState} {o : StepObs} {k n : Nat}

theorem PreUser.ofColdPath (path : ColdPath w e sig b n) (hb : Booted pin w e b) :
    PreUser (traceWith e sig b) n := by
  intro j le
  rw [(path.sub le).ring hb]
  decide

end Kernel.Proofs.Direct.MacLog
