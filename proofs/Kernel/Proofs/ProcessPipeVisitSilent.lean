import Kernel.Proofs.ProcessPipeVisitSchedule
import Kernel.Proofs.ProcessPipeVisitBoundary
import Kernel.Proofs.ScheduleRunParkDispatchCut

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessPipeVisit
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open Kernel.Proofs.Checked.Execution
open SlotModel.Schedule (roundSlot)
open SlotModel.SysTransition (procWord)
open RunGuardCold ProcessSwitch
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 450000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {k j l m t : Nat} {i : Slot} {p : Rings.Pipe} {wr : Bool}
  {xs : List UInt8} {u : Option Slot} {ret : Addr} {o : StepObs}

omit [Kernel.Proofs.NetworkConfig] in
theorem Inside.later (h : Inside e sig b j t) (lo : j ≤ l) (hi : l ≤ t) :
    Inside e sig b l t := ⟨hi,fun r a c => h.2 r (Nat.le_trans lo a) c⟩

theorem scanFrame (hw : valid w) (h : ParkScanTick w e sig u j x y o) :
    Direct.Frame ProcessRings.RowByte x.cpu.external y.cpu.external := by
  apply (h.frame hw).mono
  intro q hq
  unfold ProcessRings.RowByte at hq
  exact .inr ⟨by omega,by omega⟩

theorem advanceFrame (hw : valid w) (h : ParkAdvanceTick i w e sig j x y o) :
    Direct.Frame ProcessRings.RowByte x.cpu.external y.cpu.external := by
  rcases h with ⟨_,scan⟩ | wake
  · exact scanFrame hw scan
  apply wake.outside.mono
  intro q hq
  have := SlotModel.SysTransition.rax_nat i
  have := ProcessRun.field_nat i (off := 688) (by decide)
  have := i.isLt
  unfold ProcessRings.RowByte at hq
  exact ⟨ScanLog.input (.inr ⟨by omega,by omega⟩),
    by unfold Window; omega,by unfold Window; omega⟩

theorem countChanged (boot : Booted pin w e b)
    (cov : Execution.CoveredPrefix e sig b (t+1))
    (commit : Commit (Execution.traceWith e sig b) k t p wr xs) :
    Rings.count (traceWith e sig b) (t+1) p ≠ Rings.count (traceWith e sig b) t p := by
  have sim := ProcessBoundary.replay (sig := sig) boot
  have change := ProcessPipeCall.commitChanged commit
  unfold Rings.count at change
  rw [sim.state cov,sim.state (cov.mono (Nat.le_succ t))] at change
  exact change

omit [Kernel.Proofs.NetworkConfig] in
theorem beforeChange {P : Check} {Q : Resume.Post} (plan : Resume.PlanCost e sig P m j x Q)
    (fr : ∀ {r a c obs}, P r a c obs → Direct.Frame ProcessRings.RowByte a.cpu.external c.cpu.external)
    (act : traceWith e sig b j = x) (cov : CoveredPrefix e sig b j)
    (le : j ≤ t)
    (change : Rings.count (traceWith e sig b) (t+1) p ≠ Rings.count (traceWith e sig b) t p) :
    ∃ r y, j + m ≤ r ∧ r ≤ t ∧ traceWith e sig b r = y ∧ CoveredPrefix e sig b r ∧ Q r y := by
  have bound {r a} (path : Span e sig P j x r a) : r ≤ t := by
    apply Nat.le_of_not_lt
    intro lt
    have step := (path.traced act cov).2.2 t le lt
    exact change (ProcessRings.quiet_of_frame (s := traceWith e sig b) (t := t) (p := p)
      (fr step)).cnt
  rcases plan.until (Nat.le_succ_of_le le) with ⟨r,y,path,lo,_,out⟩ | ⟨a,path⟩
  · obtain ⟨covered,actual,_⟩ := path.traced act cov
    exact ⟨r,y,lo,bound path,actual,covered,out⟩
  exact (Nat.not_succ_le_self _ (bound path)).elim

end Kernel.Proofs.Direct.ProcessPipeVisit
