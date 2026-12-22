import Kernel.Proofs.IngressRunCuts

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunIngress
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 340000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {rx : Rx}
  {x y b z a : PlatformState} {k : Nat} {I : Invariant}
  {t u : BusCpu} {o r : StepObs} {i : Fin 16}

theorem Reached.boundary (h : Reached I w e sig b k x) :
    Resume.Boundary I w e sig b k x :=
  ⟨h.initial,h.covered,h.actual,h.inv,h.intact,h.cfg⟩

theorem Context.userLeaveEffects (ctx : Context I FilterControl w e rx sig b (k+1) x y)
    (pre : PrivateBacked x.cpu.external)
    (trip : RunNmi.UserRoundTrip i w e sig k a x z o r)
    (left : BusStep e (raiseSignal (sig (k+1)) x) t)
    (right : BusStep (withRx e rx) (raiseSignal (sig (k+1)) y) u) :
    Effects FilterControl w e rx sig b (k+1) x y t u := by
  apply ctx.splitFilter left right
  intro normal
  have same := normal.resolve_right fun bad => Bool.noConfusion (bad.2.symm.trans trip.trip.block.2)
  exact (RunNmi.returnLocal trip.replayableLeave ctx same pre).2 _ _ left right

end Kernel.Proofs.Direct.RunIngress
