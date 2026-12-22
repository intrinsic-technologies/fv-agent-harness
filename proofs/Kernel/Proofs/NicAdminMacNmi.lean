import Kernel.Proofs.NicAdminMacKernel
import Kernel.Proofs.RunNmiUser

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicAdmin.Mac
open X86 X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {I : Invariant} {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c d : PlatformState} {k : Nat} {o r : StepObs} {i : Fin 16}

theorem nmiReturn (p : RunNmi.UserRoundTrip i w e sig k a d c o r) :
    RunMac.BeforeStore e (raiseSignal (sig (k+1)) d) ∧ r.mmioWrites = [] :=
  ⟨noStores p.leaveReplays p.trip.restore.stores,p.trip.restore.quiet.2.2⟩

end Kernel.Proofs.Direct.NicAdmin.Mac
