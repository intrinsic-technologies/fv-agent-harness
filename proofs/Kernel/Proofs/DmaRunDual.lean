import Kernel.Proofs.RunServiceManaged
import Kernel.Proofs.SysTransitionStart

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.DmaRun
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open SlotModel.SysTransition (IssuedCall DispatchStep Queued)
open RunService (Managed Unused UserBoundary)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

abbrev Dual (up : Bool) (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState)
    (k : Nat) (x : PlatformState) : Prop :=
  if up then Managed e sig b 0 k x else Unused e sig b k x

namespace Dual
variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y d : PlatformState} {k j n m : Nat} {up : Bool} {o z : StepObs}
  {i : Fin 16} {ip r : Addr} {t : BusCpu}

theorem boundary (a : Dual up e sig b k x) : UserBoundary w e sig b k x := by
  cases up
  · exact .unused a
  · exact .between (Managed.toMarked a).toBetween

omit [Kernel.Proofs.NetworkConfig] in
theorem actual (a : Dual up e sig b k x) : traceWith e sig b k = x := by
  cases up
  · change Unused e sig b k x at a
    exact a.actual
  · change Managed e sig b 0 k x at a
    exact a.actual

theorem retire (a : Dual up e sig b k x) (hb : Booted pin w e b)
    (ret : UserRun.Retired w e sig k x i t) :
    Dual up e sig b (k+1) (complete e (raiseSignal (sig k) x) t).1 := by
  cases up
  · exact Unused.user a hb ret
  · exact Managed.retire a hb ret

end Dual
end Kernel.Proofs.Direct.DmaRun
