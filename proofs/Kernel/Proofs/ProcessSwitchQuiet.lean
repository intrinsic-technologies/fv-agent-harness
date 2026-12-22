import Kernel.Proofs.ProcessSwitchReady
import Kernel.Proofs.ProcessSwitchSelect
import Kernel.Proofs.ScheduleRunQueueReloadFrame

namespace Kernel.Proofs.Direct.ProcessSwitch.NoDoorbell
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Checked.Execution
open RunGuardCold
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 450000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y a : PlatformState} {u : Option (Fin 16)} {ret nr : Addr} {v : Fin 16}
  {j k l m first n : Nat} {idle flag : Bool}

theorem trans (ordered : j ≤ k) (left : NoDoorbell e sig b j k) (right : NoDoorbell e sig b k l) :
    NoDoorbell e sig b j l := by
  intro t lo hi priv
  rcases Nat.lt_or_ge t k with lt | le
  · exact left t lo lt priv
  exact right t le hi fun r low high => priv r (by omega) high

theorem untilUser (silent : NoDoorbell e sig b j k) (lo : j ≤ k)
    (user : (traceWith e sig b k).cpu.CPL = 3) : NoDoorbell e sig b j l := by
  intro t lower _ priv
  rcases Nat.lt_or_ge t k with lt | le
  · exact silent t lower lt priv
  exact absurd ((priv k lo le).symm.trans user) (by decide)

theorem ofSpan {P : Check} (path : Span e sig P k x l y)
    (quiet : ∀ {r c d o}, P r c d o → o.mmioWrites = [])
    (actual : traceWith e sig b k = x) (cov : CoveredPrefix e sig b k) :
    NoDoorbell e sig b k l := by
  intro t lo hi _
  have none := quiet ((path.traced actual cov).2.2 t lo hi)
  unfold Tx.txDoorbellWrites
  rw [none]
  rfl

variable [Kernel.Proofs.NetworkConfig]

theorem scan (hw : valid w) (path : Span e sig (ParkScanTick w e sig u) k x l y)
    (actual : traceWith e sig b k = x) (cov : CoveredPrefix e sig b k) :
    NoDoorbell e sig b k l :=
  ofSpan path (fun s => (parkScanChecks (b := b) hw s.root).2.empty) actual cov

theorem install (hb : Booted pin w e b)
    (path : Span e sig (ParkInstallTick e sig (Schedule.ChangeDetail w e sig v)) k x l y)
    (actual : traceWith e sig b k = x) (cov : CoveredPrefix e sig b k) :
    NoDoorbell e sig b k l :=
  ofSpan (ParkInstallTick.log path)
    (fun s => (RunService.GuardedCpu.recordedChange hb.1 hb.2.1 s).empty) actual cov

theorem retry (h : ParkHandler w e sig b u ret idle first n flag k x j a)
    (out : ParkReturn w e sig b u ret idle flag nr j a m l y) :
    NoDoorbell e sig b k l :=
  (ofSpan h.dispatch (fun s => (RunService.QuietCpu.trap s.1.1.1).empty)
    h.entry.facts.actual h.entry.facts.covered).trans (by have := h.elapsed; omega)
    (ofSpan out.history (fun s => s.2.2.2.2.1.empty) h.facts.actual h.facts.covered)

theorem advance (hw : valid w) (path : Span e sig (ParkAdvanceTick v w e sig) k x l y)
    (actual : traceWith e sig b k = x) (cov : CoveredPrefix e sig b k) :
    NoDoorbell e sig b k l :=
  ofSpan path (fun s => (s.checks (b := b) hw).2.empty) actual cov

end Kernel.Proofs.Direct.ProcessSwitch.NoDoorbell
