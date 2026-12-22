import Kernel.Proofs.UserFaultLeafReturnVisit
import Kernel.Proofs.RunGuardPhysicalReturnVisit
import Kernel.Proofs.RunGuardPhysicalVisit

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open NetRun.DenialVisit (AtCut PhysicalTick VisitInvariant guardedUpdatePlan)
open SlotModel.FaultDispatch.RolesCut (through span_le)
open SlotModel.Kill (Family)
open Registry.PC.ReturnJournal (Extra)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

def Known (T : Check) : Check := fun k a c o => T k a c o ∧
  (c.cpu.CPL = 0 ∨ (RankedVisitInputs a ∧ Frame Inputs a.cpu.external c.cpu.external))

structure KnownFacts (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (T : Check) : Prop where
  check : ∀ {k a c o}, valid w → EnvValid c6iMetalLayout e → Edge e sig k a c o → T k a c o →
    Assembly.Slice.StrongTick w e sig b k a c o ∧ RunService.GuardedCpu w e sig k a c o
  frame : ∀ {k a c o}, valid w → T k a c o → RestoreFrame a c
  guard : ∀ {k}, Booted pin w e b →
    Edge e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k) →
    T k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k) →
    NetRun.GuardedAt e sig b k (traceWith e sig b k)
  rx : ∀ {k a c o}, T k a c o → a.cpu.RIP ≠ FsRun.lm.rxCopyEntryPc
  rows : ∀ {k}, valid w →
    T k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k) →
    SlotModel.SysTransition.RowsAt e sig b k
  parents : ∀ {k a c o}, valid w → T k a c o → ProcessParent.Safe e sig k a c
  family : ∀ {k a c o}, valid w → T k a c o → Family a.cpu.external → Family c.cpu.external

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a : PlatformState} {start j n : Nat} {T U : Check} {V : Resume.Post}

theorem KnownFacts.or (f : KnownFacts w e sig b T) (g : KnownFacts w e sig b U) :
    KnownFacts w e sig b (fun k a c o => T k a c o ∨ U k a c o) where
  check hw he edge step := step.elim (f.check hw he edge) (g.check hw he edge)
  frame hw step := step.elim (f.frame hw) (g.frame hw)
  guard hb edge step := step.elim (f.guard hb edge) (g.guard hb edge)
  rx step := step.elim f.rx g.rx
  rows hw step := step.elim (f.rows hw) (g.rows hw)
  parents hw step := by
    intro init src dst cov
    rcases step with left | right
    · exact f.parents hw left src dst cov
    · exact g.parents hw right src dst cov
  family hw step := step.elim (f.family hw) (g.family hw)

theorem KnownFacts.plan (facts : KnownFacts w e sig b T)
    (cut : AtCut VisitInvariant w e sig b start j a)
    (seen : ∃ t ≤ j, (traceWith e sig b t).cpu.CPL = 3)
    (dev : Assembly.Device w e sig b j a) (reg : RunService.Registration e sig b j a)
    (roles : ProcessRun.Roles (traceWith e sig b) j)
    (path : Resume.PlanCost e sig (Known T) n j a V) :
    Resume.PlanCost e sig (PhysicalTick VisitInvariant w e sig b) n j a V := by
  have act := cut.actual
  subst a
  have hb := cut.boot
  refine guardedUpdatePlan hb cut.covered dev reg cut.balance (cut.extra seen).calibrated
    cut.held path (fun edge step => facts.check hb.1 hb.2.1 edge step.1) ?_
  intro t cov history edge step
  have fr := facts.frame hb.1 step.1
  obtain ⟨strong,cpu⟩ := facts.check hb.1 hb.2.1 edge step.1
  have rolesT : ProcessRun.Roles (traceWith e sig b) t := by
    refine through (span_le history) ?_ roles
    intro s lo hi current
    have fs := facts.frame hb.1 ((history.traced rfl cut.covered).2.2 s lo hi).1
    exact ⟨fs.action.step current,fs.skip⟩
  refine ⟨fr.site (facts.rx step.1) cpu.priv (facts.guard hb edge step.1) (facts.rows hb.1 step.1),
    fun cal => cal.frame (Nat.le_succ t) (fr.accounts.mono fun _ hp => .inr (.inl hp)),
    fr.pid rolesT (facts.parents hb.1 step.1 rfl rfl cov),fun h => ?_⟩
  rcases step.2 with kernel | ⟨ready,mem⟩
  · refine VisitInvariant.afterRoles hb edge cpu strong.1.2 kernel (facts.family hb.1 step.1)
      (fun _ => .inr ?_) (fr.accounts.mono fun _ hp => .inr (.inl hp)) h
    exact ⟨j,_,dev,reg,cut.covered,history.map fun _ _ _ _ e' s => (facts.check hb.1 hb.2.1 e' s.1).2⟩
  · exact ready.update hb edge cpu strong.1.2 mem h

theorem TickFacts.known (facts : TickFacts w e sig b T)
    (skip : ∀ {k a c o}, T k a c o → Registry.PC.skip a) : KnownFacts w e sig b T where
  check hw _ edge step := facts.check hw edge step
  frame hw step := ⟨facts.accounts hw step,.inl (facts.roles step),skip step⟩
  guard hb edge step := facts.guard hb edge step
  rx step := facts.rx step
  rows hw step := (facts.rows hw step).actual
  parents _ step := ProcessParent.Safe.frame (facts.roles step)
  family hw step f := f.frame (facts.roles step) ((facts.accounts hw step).mono fun _ hp => .inl hp)

theorem reapKnown {g : PlatformState} {i : Fin 16} :
    KnownFacts w e sig b (TrapReapOccupied w e sig g i) where
  check hw _ edge step := step.1.checks hw edge
  frame hw step := step.1.frame hw
  guard hb edge step := step.1.guard hb rfl edge
  rx step := step.1.rx
  rows hw step := step.1.rows hw
  parents _ step := step.2.parents
  family hw step := step.1.family hw step.2

theorem savedKnown {i : Fin 16} {f : Addr} :
    KnownFacts w e sig b (ReturnLog.Saved Extra w e sig i f) where
  check hw he edge step := (RankedTick.saved step.narrow).checks hw he edge
  frame hw step := (RankedTick.saved step.narrow).frame hw
  guard hb edge step := step.narrow.guard hb rfl edge
  rx step := (RankedTick.saved step.narrow).rx
  rows hw step := (RankedTick.saved step.narrow).rows hw
  parents hw step := ProcessParent.Safe.frame ((step.keeps hw).mono fun _ hp => .inl (.inl hp))
  family hw step := (RankedTick.saved step.narrow).family hw
    (ZombieBefore.ofRoles ((step.keeps hw).mono fun _ hp => .inl (.inl hp)))

end Kernel.Proofs.Direct.RunGuardCold
