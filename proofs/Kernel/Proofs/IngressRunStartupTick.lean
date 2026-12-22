import Kernel.Proofs.IngressRunLocalTick
import Kernel.Proofs.IngressRunReport
import Kernel.Proofs.ScheduleRunStartupRegistry

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunIngress
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {rx : Rx}
  {b x y z : PlatformState} {k h : Nat} {I : Invariant} {dest : Destination}
  {o : StepObs} {ip sp : Addr} {online : Bool} {pid : BitVec 32}

theorem Context.beforeTick (ctx : Context I FilterControl w e rx sig b k x y)
    (early : BeforePosts e sig b (k+1) z) : AtTick w e rx sig b k x y := by
  refine ⟨?_,fun _ _ left right => ctx.earlyEffects early left right⟩
  have same := ctx.left.actual.symm.trans
    ((early.same rx (Nat.le_succ k)).symm.trans ctx.right.actual)
  subst y
  exact fun _ => rfl

theorem Context.reportTick (ctx : Context I FilterControl w e rx sig b k x y)
    (pre : PrivateBacked x.cpu.external) (check : Console.Report.Check dest w e sig b k x z o) :
    AtTick w e rx sig b k x y := by
  refine ⟨?_,fun _ _ left right => ctx.reportEffects pre check left right⟩
  intro user
  rw [check.ring] at user
  contradiction

end Kernel.Proofs.Direct.RunIngress
