import Kernel.Proofs.AssemblyFreeRole
import Kernel.Proofs.RunGuardPhysicalTrapOccupied

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open NetRun.DenialVisit (AtCut PhysicalTick VisitInvariant guardedUpdatePlan)
open SlotModel.FaultDispatch.RolesCut (through span_le)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 440000
set_option pp.structureInstances false

structure ReapCarry (H : Invariant) (w : InitialWorld) (e : PlatformEnv)
    (sig : SignalSchedule) (b g : PlatformState) (i : Fin 16) (j : Nat) (a : PlatformState) : Prop where
  calibrated : H w e sig b j a → NetRun.Calibrated e sig b j a
  update : ∀ {k}, CoveredPrefix e sig b k →
    Span e sig (TrapReapOccupied w e sig g i) j a k (traceWith e sig b k) →
    Edge e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k) →
    TrapReapOccupied w e sig g i k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k) →
    H w e sig b k (traceWith e sig b k) → H w e sig b (k+1) (traceWith e sig b (k+1))

variable {H : Invariant} {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b g a x y : PlatformState} {start j k n : Nat} {i : Fin 16} {o : StepObs} {V : Resume.Post}

theorem reapRoles (path : Span e sig (TrapReapOccupied w e sig g i) j a k x)
    (hw : valid w) (actual : traceWith e sig b j = a) (cv : CoveredPrefix e sig b j)
    (roles : ProcessRun.Roles (traceWith e sig b) j) :
    ProcessRun.Roles (traceWith e sig b) k := by
  refine through (span_le path) ?_ roles
  intro t lo hi current
  have fr := ((path.traced actual cv).2.2 t lo hi).1.frame hw
  exact ⟨fr.action.step current,fr.skip⟩

theorem ReapCarry.plan (carry : ReapCarry H w e sig b g i j a)
    (cut : AtCut H w e sig b start j a)
    (seen : ∃ t ≤ j, (traceWith e sig b t).cpu.CPL = 3)
    (dev : Assembly.Device w e sig b j a) (reg : RunService.Registration e sig b j a)
    (roles : ProcessRun.Roles (traceWith e sig b) j)
    (path : Resume.PlanCost e sig (TrapReapOccupied w e sig g i) n j a V) :
    Resume.PlanCost e sig (PhysicalTick H w e sig b) n j a V := by
  have act := cut.actual
  subst a
  have hb := cut.boot
  refine guardedUpdatePlan hb cut.covered dev reg cut.balance
    (carry.calibrated (cut.extra seen)) cut.held path
    (fun edge step => step.1.checks hb.1 edge) ?_
  intro t cov history edge step
  have fr := step.1.frame hb.1
  exact ⟨step.1.site hb edge,
    fun cal => cal.frame (Nat.le_succ t) (fr.accounts.mono fun _ hp => .inr (.inl hp)),
    fr.pid (reapRoles history hb.1 rfl cut.covered roles) (step.2.parents rfl rfl cov),
    carry.update cov history edge step⟩

theorem TrapReapEvent.kernelEnd (step : TrapReapEvent w e sig g i k x y o) :
    y.cpu.CPL = 0 := by
  cases step with
  | release t => exact t.control.1.1.1.1.priv.2
  | unmap t => exact cleanupKernelEnd t
  | orphan t => exact t.detail.control.1.1.1.1.priv.2
  | pop t => exact t.control.1.1.1.1.priv.2
  | scan t => exact t.root.1.1.1.priv.2

theorem reapVisitCarry (cut : AtCut VisitInvariant w e sig b start j a)
    (dev : Assembly.Device w e sig b j a) (reg : RunService.Registration e sig b j a) :
    ReapCarry VisitInvariant w e sig b g i j a := by
  refine ⟨fun h => h.calibrated,?_⟩
  intro t _ path edge step h
  have hb := cut.boot
  obtain ⟨strong,cpu⟩ := step.1.checks (b := b) hb.1 edge
  have fr := step.1.frame hb.1
  refine VisitInvariant.afterRoles hb edge cpu strong.1.2 step.1.kernelEnd
    (step.1.family hb.1 step.2) (fun _ => .inr ?_)
    (fr.accounts.mono fun _ hp => .inr (.inl hp)) h
  exact ⟨j,a,dev,reg,cut.covered,path.map fun _ _ _ _ e' s => (s.1.checks (b := b) hb.1 e').2⟩

end Kernel.Proofs.Direct.RunGuardCold
