import Kernel.Proofs.RunNmiSequence
import Kernel.Proofs.UserRunAdvance

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunNmi
open X86 X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {b c start : PlatformState} {e : PlatformEnv} {w : InitialWorld}
variable {sig : SignalSchedule} {k j n : Nat} {i : Fin 16} {I : Invariant}

structure Resumed (i : Fin 16) (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (start : PlatformState) (j : Nat) (c : PlatformState) : Prop where
  boundary : Resume.Boundary (RunPrefix (AtSlot i)) w e sig start j c
  clear : ¬ UserRun.TakeNmi (input e (raiseSignal (sig j) c))

theorem Resumed.user (h : Resumed i w e sig start j c) : UserRun.AtUser w sig j i c :=
  h.boundary.inv.2

end Kernel.Proofs.Direct.RunNmi
