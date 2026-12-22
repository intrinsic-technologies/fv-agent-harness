import Kernel.Proofs.NicExecGuard
import Kernel.Proofs.IngressRunCuts
import Kernel.Proofs.IngressRunBoundary

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunIngress
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 310000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {rx : Rx}
  {x y b z : PlatformState} {k : Nat} {I : Invariant}
  {t u : BusCpu} {o : StepObs}

theorem Context.otherLive (ctx : Context I FilterControl w e rx sig b k x y)
    (same : CpuEq x y) (h : Live.Ready w e x) :
    Live.Ready w (withRx e rx) y := by
  have f := ctx.otherBoundary same (.ofLive h)
  have fix : fixedPart (input (withRx e rx) y) = fixedPart (input e x) :=
    (congrArg fixedPart (same.bus e (withRx e rx))).symm
  refine ⟨⟨f.world,f.code,f.present,?_,f.run,f.aet,f.masked,f.free,f.vmx,f.event⟩,
    ⟨f.tables,f.backed,?_,f.vmx,f.nt,f.vm⟩,f.precise,f.dma,f.bar⟩
  · intro tick
    exact EntryCore.transfer (inst := mkStepBindings e.staticBindings tick)
      (h.cpu.atTime tick) fix (fun p hp => RunNmi.publicTables ctx p (.inl hp))
  · exact (congrArg (·.SS) fix).trans h.context.ss

theorem quietBacked (step : NicExec.Quiet w e sig k x z o)
    (pre : PrivateBacked x.cpu.external) (edge : Edge e sig k x z o) :
    PrivateBacked z.cpu.external := by
  cases step with
  | issue site wit => exact (Replayable.ordinary site wit).preserve pre edge
  | enter _ trip => exact (Replayable.enter trip).preserve pre edge
  | leave trip => exact (Replayable.leave trip).preserve pre edge

theorem Context.quietEffects (ctx : Context I FilterControl w e rx sig b k x y)
    (pre : PrivateBacked x.cpu.external) (step : NicExec.Quiet w e sig k x z o)
    (left : BusStep e (raiseSignal (sig k) x) t)
    (right : BusStep (withRx e rx) (raiseSignal (sig k) y) u) :
    Effects FilterControl w e rx sig b k x y t u := by
  apply ctx.splitFilter left right
  intro normal
  have same : CpuEq x y := normal.elim And.left And.left
  cases step with
  | issue site wit => exact ctx.ordinaryEffects same pre site wit left right
  | enter ready trip =>
    have other := (ctx.otherLive same ready).raise (sig k)
    have ev := congrArg (fun q : X86.State Ram => q.Current_Event) (same.raise (sig k))
    change (raiseSignal (sig k) x).cpu.Current_Event = (raiseSignal (sig k) y).cpu.Current_Event at ev
    have pending : Resume.Pending (raiseSignal (sig k) y) := by
      unfold Resume.Pending
      rw [← ev]
      exact trip.eligible.1
    exact ctx.liveEntry same pre left right (RunSecurity.bus_unique left trip.uniformEnter.1)
      (RunSecurity.bus_unique right (Nmi.uniform_enter other.cpu other.context pending).1)
  | leave trip =>
    have together := normal.resolve_right fun bad =>
      Bool.noConfusion (bad.2.symm.trans trip.trip.block.2)
    exact ctx.liveEffects together pre (.leave trip) left right

end Kernel.Proofs.Direct.RunIngress
