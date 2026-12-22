import Kernel.Proofs.ProcessPipeVisitSilent
import Kernel.Proofs.ProcessPipeVisitTrace

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessPipeVisit
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open Kernel.Spec.Execution ProcessPipeCall RunGuardCold PipeRetry
open SlotModel.Schedule (roundSlot retrySp)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x a : PlatformState} {k j d l : Nat} {p : Rings.Pipe} {wr : Bool}
  {u : Option Slot} {ret : Addr} {idle flag : Bool} {first n : Nat}

theorem quietUntilHandler {ip : Addr}
    (h : ParkHandler w e sig b u ret idle first n flag d x l a)
    (old : Sleeping w e sig b (roundSlot first n) j ip d x)
    (cut : ParkDispatchCut w e sig (roundSlot first n) (retrySp idle) d x l a)
    (start : FirstUser (traceWith e sig b) k)
    (issue : ScalarIssue (traceWith e sig b) k (roundSlot first n) j p wr) :
    ∀ v, j < v → v < l → ∀ ys, ¬ Commit (traceWith e sig b) k v p wr ys := by
  have sim := ProcessBoundary.replay (sig := sig) h.facts.boot
  have cov := sim.covered.mpr h.facts.covered
  intro v jv vl ys prior
  rcases Nat.lt_or_ge v d with vd | dv
  · exact old.quiet start issue v jv vd ys prior
  obtain ⟨_,_,_,_,front,_,back,_⟩ := cut
  have path := (front.trans back).traced h.entry.facts.actual h.entry.facts.covered
  have hit := path.2.2 v dv vl
  apply countChanged h.facts.boot (cov.mono vl) prior
  exact (ProcessRings.quiet_of_frame (s := Checked.Execution.traceWith e sig b) (t := v)
    (p := p) (scanFrame h.facts.boot.1 (parkDispatchScan hit))).cnt

end Kernel.Proofs.Direct.ProcessPipeVisit
