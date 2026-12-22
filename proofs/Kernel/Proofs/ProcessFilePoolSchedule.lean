import Kernel.Proofs.ProcessFilePoolOpen
import Kernel.Proofs.ScheduleRunParkScanTrace
import Kernel.Proofs.ScheduleRunParkWakeFrame
import Kernel.Proofs.ScheduleRunParkWakeTrace

namespace Kernel.Proofs.Direct.ProcessFilePool

open Kernel.Spec Kernel.Spec.World Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open RunGuardCold (ParkScanTick ParkWakeTick)
open ProcessFiles (FileKeep)
set_option autoImplicit false
set_option maxRecDepth 8192

variable {s : TraceStates} {i j k : Nat}
  {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {u : Option (Fin 16)} {v : Fin 16} {b : PlatformState}

theorem WhileLive.refl (s : TraceStates) (k : Nat) : WhileLive s k k := by
  intro _ fd o u held
  exact keepsOfFrames (i := k) (j := k) (fun _ lo hi => False.elim (by omega)) held

theorem WhileLive.step
    (fr : Frame FileKeep (s k).cpu.external (s (k+1)).cpu.external) :
    WhileLive s k (k+1) := by
  intro _
  apply keepsOfFrames
  intro l lo hi
  obtain rfl : l = k := by omega
  exact fr

variable [Kernel.Proofs.NetworkConfig]

theorem WhileLive.scan (hw : valid w)
    (hit : ParkScanTick w e sig u k (traceWith e sig b k) (traceWith e sig b (k+1))
      (obsWith e sig b k)) : WhileLive (traceWith e sig b) k (k+1) :=
  step ((hit.frame hw).mono fun _ h => .inr (FileKeep.bounds h))

theorem WhileLive.wake (_hw : valid w)
    (hit : ParkWakeTick v w e sig k (traceWith e sig b k) (traceWith e sig b (k+1))
      (obsWith e sig b k)) : WhileLive (traceWith e sig b) k (k+1) :=
  step ((RunGuardCold.ParkWake.tables hit.outside).mono fun _ h => tableBytes h)

end Kernel.Proofs.Direct.ProcessFilePool
