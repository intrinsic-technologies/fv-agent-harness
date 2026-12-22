import Kernel.Proofs.ScheduleRunParkInstallTrace
import Kernel.Proofs.ScheduleRunParkResumePhysical

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions

open Schedule (ChangeDetail)
open NetRun.DenialVisit (AtCut PhysicalTick PhysicalPlan guardedUpdatePlan)
open SlotModel.Schedule (stateWord LoadSite)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 440000
set_option pp.structureInstances false

structure ParkInstallCarry (H : Invariant) : Prop where
  calibrated : ∀ {w e sig b k x}, H w e sig b k x → NetRun.Calibrated e sig b k x
  update : ∀ {w e sig b k v}, Booted pin w e b → CoveredPrefix e sig b k →
    Edge e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k) →
    ParkInstallTick e sig (ChangeDetail w e sig v) k (traceWith e sig b k)
      (traceWith e sig b (k+1)) (obsWith e sig b k) →
    H w e sig b k (traceWith e sig b k) → H w e sig b (k+1) (traceWith e sig b (k+1))

variable {H : Invariant} {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x : PlatformState} {start k cost : Nat} {ret : Addr} {u : Option (Fin 16)}
  {v : Fin 16} {V : Resume.Post}

theorem ParkInstallCarry.plan (carry : ParkInstallCarry H) (cut : AtCut H w e sig b start k x)
    (seen : ∃ t ≤ k, (traceWith e sig b t).cpu.CPL = 3)
    (dev : Assembly.Device w e sig b k x) (reg : RunService.Registration e sig b k x)
    (path : Resume.PlanCost e sig (ParkInstallTick e sig (ChangeDetail w e sig v)) cost k x V) :
    Resume.PlanCost e sig (PhysicalTick H w e sig b) cost k x V := by
  have act := cut.actual
  subst x
  have hb := cut.boot
  refine guardedUpdatePlan hb cut.covered dev reg cut.balance
    (carry.calibrated (cut.extra seen)) cut.held path (fun edge step => step.checks hb.1 hb.2.1 edge) ?_
  intro t cov _ edge step
  exact ⟨step.site hb edge,
    fun cal => cal.frame (Nat.le_succ t) (step.2.accounts.mono fun _ hp => .inr (.inl hp)),
    fun old => old.frame step.1.1.2.roles (step.2.accounts.mono fun _ hp => .inl hp),
    carry.update hb cov edge step⟩

end Kernel.Proofs.Direct.RunGuardCold
