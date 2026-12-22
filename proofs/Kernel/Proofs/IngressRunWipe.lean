import Kernel.Proofs.IngressRunSwitch
import Kernel.Proofs.EntryRestoreRepScheduled

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunIngress
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions EntryRestore.Rep
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 330000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {rx : Rx}
  {x y b z : PlatformState} {i k : Nat} {I : Invariant}
  {t u : BusCpu} {o : StepObs} {j : Wipe}

omit [Kernel.Proofs.NetworkConfig] in
theorem wipePublic (hw : valid w) (p : Addr) (hp : j.area p) : ¬ Excluded p := by
  have disjoint := Wipe.separated hp hw
  intro hit
  rcases UserRun.excluded_cases hit with dma | nmi
  · exact disjoint.2.1 (.inl dma)
  · exact disjoint.2.2.2.2.2 nmi

theorem Context.wipeEffects (ctx : Context I FilterControl w e rx sig b k x y)
    (pre : PrivateBacked x.cpu.external) (step : Wipe.Checked w e sig j k x z o)
    (left : BusStep e (raiseSignal (sig k) x) t)
    (right : BusStep (withRx e rx) (raiseSignal (sig k) y) u) :
    Effects FilterControl w e rx sig b k x y t u := by
  cases step with
  | ordinary hit =>
    have h := hit.cur.raise (sig k)
    have sep := wipePublic (w := w) (j := j) ctx.left.initial.1
    refine ctx.publicEffects pre hit.step ?_ hit.raised.cpu.free
      ((h.frame e).mono fun p hp inArea => sep p inArea hp) left right
    intro m st same
    exact h.replay hit.raised.cpu hit.clear st support_public sep same
  | enter _ _ trip =>
    exact ctx.splitFilter left right fun normal =>
      RunNmi.Prepared.entryEffects trip.prepared ctx (normal.elim And.left And.left) pre left right
  | leave _ _ trip =>
    apply ctx.splitFilter left right
    intro normal
    have same := normal.resolve_right fun bad =>
      Bool.noConfusion (bad.2.symm.trans trip.trip.block.2)
    exact ctx.liveEffects same pre trip.toKernelTrip.replayableLeave left right

end Kernel.Proofs.Direct.RunIngress
