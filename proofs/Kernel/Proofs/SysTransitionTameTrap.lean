import Kernel.Proofs.SysTransitionTrapCode
import Kernel.Proofs.SysTransitionParkTick
import Kernel.Proofs.SlotTameTrack

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel.NanoTime.Sys (WithControl)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {n k : Nat} {b : PlatformState} {C : Prop} {K D : Addr → Prop} {J : Addr → UInt8 → Prop}
  {Q : View → Prop} {x z : View} {R : Resume.Post}

def TameKc (K : Addr → Prop) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun k a c o => StoresAvoid K e sig k a ∧ Trap.MxKeeps k a c o

theorem TameKc.pause {k : Nat} {a c : PlatformState} {o : StepObs}
    (p : Trap.Interruption w e sig k a c o)
    (nmi : ∀ p, K p → ¬ NmiFrameBytes awsInterruptProfile p) : TameKc K e sig k a c o :=
  ⟨pause_avoid p nmi,p.mxKeeps⟩

end Kernel.Proofs.Direct.SlotModel.SysTransition
