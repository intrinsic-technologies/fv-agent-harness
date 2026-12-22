import Kernel.Proofs.BootContinuationAttempt

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.BootPair
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c model : PlatformState} {i j k n : Nat} {o : StepObs}
  {Z : Resume.Post} {P : Check}

def ReplayStep (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun i b _ _ => ModelReplay w e sig i b

def UserOrIdlePost (Z : Resume.Post) : Resume.Post :=
  fun i b => Resume.UserOrIdle i b ∧ Z i b

def NextVisit (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (Z : Resume.Post) (i : Nat) (b : PlatformState) : Prop :=
  ModelReplay w e sig i b ∧
    (UserGap e (raiseSignal (sig i) b) ∨
      ∃ c o, Edge e sig i b c o ∧
        Resume.Plan e sig (ReplayStep w e sig) (i+1) c (UserOrIdlePost Z))

def FirstVisit (Z : Resume.Post) : Resume.Post :=
  fun i b => Resume.SlotZero i b ∧ Z i b

end Kernel.Proofs.Direct.BootPair
