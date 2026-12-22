import Kernel.Proofs.IngressRunBootMemory
import Kernel.Proofs.IngressRunWipe
import Kernel.Proofs.ConsoleRunInstallCheck

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunIngress
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions EntryRestore
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 310000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {rx : Rx}
  {x y b c : PlatformState} {k : Nat} {I : Invariant} {t u : BusCpu} {o : StepObs}

theorem Context.pageStoreEffects (ctx : Context I FilterControl w e rx sig b k x y)
    (pre : PrivateBacked x.cpu.external) (step : Console.PageStore.Checked w e sig k x c o)
    (left : BusStep e (raiseSignal (sig k) x) t)
    (right : BusStep (withRx e rx) (raiseSignal (sig k) y) u) :
    Effects FilterControl w e rx sig b k x y t u := by
  cases step with
  | issue _ wit => exact ctx.bootMemoryEffects pre wit Copy.Agree.low left right
  | enter ready trip => exact ctx.quietEffects pre (.enter ready.toReady trip) left right
  | leave _ trip => exact ctx.quietEffects pre (.leave trip) left right

theorem Context.handoffEffects (ctx : Context I FilterControl w e rx sig b k x y)
    (pre : PrivateBacked x.cpu.external) (step : Handoff.EntryCheck w e sig k x c o)
    (left : BusStep e (raiseSignal (sig k) x) t)
    (right : BusStep (withRx e rx) (raiseSignal (sig k) y) u) :
    Effects FilterControl w e rx sig b k x y t u := by
  rcases step with guard | wipe
  · exact ctx.quietEffects pre guard.1 left right
  · exact ctx.wipeEffects pre wipe left right

theorem Context.installEffects (ctx : Context I FilterControl w e rx sig b k x y)
    (pre : PrivateBacked x.cpu.external) (step : Console.Payload.InstallCheck w e sig k x c o)
    (left : BusStep e (raiseSignal (sig k) x) t)
    (right : BusStep (withRx e rx) (raiseSignal (sig k) y) u) :
    Effects FilterControl w e rx sig b k x y t u := by
  rcases step with (read | store) | wipe
  · exact ctx.handoffEffects pre (.inl read) left right
  · exact ctx.pageStoreEffects pre store left right
  · exact ctx.wipeEffects pre wipe left right

theorem installReplay (step : Console.Payload.InstallCheck w e sig k x c o) :
    MacLog.Replays e (raiseSignal (sig k) x) := by
  rcases step with (read | store) | wipe
  · exact Handoff.EntryCheck.replays (.inl read)
  · exact store.replays
  · exact wipe.replays

end Kernel.Proofs.Direct.RunIngress
