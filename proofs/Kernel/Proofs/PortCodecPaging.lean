import Kernel.Proofs.PortCodecBoot
import Kernel.Proofs.RunCold
import Kernel.Proofs.NicBarSetup

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.PortCodec
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Proofs.Checked.Ena
open Kernel.Spec.Guarantees.Definitions
open scoped Kernel.Proofs.Direct.Service
openEnaInternals

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {model a b c : PlatformState} {l i j k : Nat}

def AtResetMac (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (model : PlatformState) (j : Nat) (c : PlatformState) : Prop :=
  AtReset w e sig model j c ∧ RunMac.Cursor w e sig model j c

end Kernel.Proofs.Direct.PortCodec
