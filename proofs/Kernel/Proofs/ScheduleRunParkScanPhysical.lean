import Kernel.Proofs.ScheduleRunParkAdvanceTrace
import Kernel.Proofs.ScheduleRunParkDispatchTrace
import Kernel.Proofs.ScheduleRunParkDriver
import Kernel.Proofs.AssemblyLeafPlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions

open NetRun.DenialVisit (AtCut PhysicalTick PhysicalPlan guardedUpdatePlan)
open SlotModel.Schedule (roundSlot switchRetry stateWord scanTop ScanWords AtPop)
open SlotModel.SysTransition (slotNum procWord)
open Assembly.Slice (ScanStop)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 440000
set_option pp.structureInstances false

structure ParkCarry (H : Invariant) : Prop where
  calibrated : ∀ {w e sig b k x}, H w e sig b k x → NetRun.Calibrated e sig b k x
  update : ∀ {w e sig b k v}, Booted pin w e b → CoveredPrefix e sig b k →
    Edge e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k) →
    ParkAdvanceTick v w e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k) →
    H w e sig b k (traceWith e sig b k) → H w e sig b (k+1) (traceWith e sig b (k+1))

variable {H : Invariant} {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y a : PlatformState} {start k j l m first n cost : Nat} {ret : Addr}
  {u dest : Option (Fin 16)} {idle flag : Bool} {v : Fin 16} {V : Resume.Post}

theorem ParkCarry.advancePlan (carry : ParkCarry H) (cut : AtCut H w e sig b start k x)
    (seen : ∃ t ≤ k, (traceWith e sig b t).cpu.CPL = 3)
    (dev : Assembly.Device w e sig b k x) (reg : RunService.Registration e sig b k x)
    (path : Resume.PlanCost e sig (ParkAdvanceTick v w e sig) cost k x V) :
    Resume.PlanCost e sig (PhysicalTick H w e sig b) cost k x V := by
  have act := cut.actual
  subst x
  have hb := cut.boot
  refine guardedUpdatePlan hb cut.covered dev reg cut.balance
    (carry.calibrated (cut.extra seen)) cut.held path (fun _ step => step.checks hb.1) ?_
  intro t cov _ edge step
  exact ⟨step.site hb edge,fun cal => cal.frame (Nat.le_succ t) (step.clock hb.1),
    fun old => step.pid hb.1 old,carry.update hb cov edge step⟩

theorem ParkCarry.scanPlan (carry : ParkCarry H) (cut : AtCut H w e sig b start k x)
    (seen : ∃ t ≤ k, (traceWith e sig b t).cpu.CPL = 3)
    (dev : Assembly.Device w e sig b k x) (reg : RunService.Registration e sig b k x)
    (path : Resume.PlanCost e sig (ParkScanTick w e sig dest) cost k x V) :
    Resume.PlanCost e sig (PhysicalTick H w e sig b) cost k x V :=
  carry.advancePlan cut seen dev reg
    (path.map (Q := ParkAdvanceTick 0 w e sig) fun _ _ _ _ _ s => .inl ⟨dest,s⟩)

end Kernel.Proofs.Direct.RunGuardCold
