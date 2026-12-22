import Kernel.Proofs.LoaderBoundaryJoin
import Kernel.Proofs.HighCertPublic

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.LoaderBoundary
open X86 X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i n m : Nat}
  {b c : PlatformState} {o : StepObs} {J : Addr → UInt8 → Prop}
  {Q R : View → Prop} {S : Resume.Post} {x : View} {op : Form}

def Tracked (J : Addr → UInt8 → Prop) (w : InitialWorld) (e : PlatformEnv)
    (sig : SignalSchedule) : Check :=
  fun i b c o => Mixed J w e sig i b c o ∧ Live.Tracked w e sig i b c o

theorem Tracked.run (step : Tracked J w e sig i b c o) : RunEdge w e sig i b c o :=
  RunEdge.live step.2

theorem Tracked.staging (step : Tracked J w e sig i b c o) :
    Console.StagingStep e (raiseSignal (sig i) b) c o := step.1.staging

end Kernel.Proofs.Direct.LoaderBoundary
