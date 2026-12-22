import Kernel.Proofs.SlotPrivateCopy
import Kernel.Proofs.HighCertKernelPlan
import Kernel.Proofs.HighCertShadow
import Kernel.Proofs.SysTransitionReadsDirect

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.HighCert
open X86 X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {C : Prop} {D : Addr → Prop} {J : Addr → UInt8 → Prop} {n : Nat} {x z : View}
  {Q : View → Prop}

def PrivateCheck (C : Prop) (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) :
    Check :=
  fun k a c o => Live.Tracked w e sig k a c o ∧ (C → SlotModel.SysTransition.ReadsAt e sig k a)

theorem PrivateCheck.pause {k : Nat} {a c : PlatformState} {o : StepObs}
    (p : KernelPauseStep w e sig k a c o) : PrivateCheck C w e sig k a c o :=
  ⟨p.slot.live,fun _ => SlotModel.SysTransition.pause_reads p⟩

end Kernel.Proofs.Direct.SlotModel.HighCert
