import Kernel.Proofs.UserCopyFaultFinal
import Kernel.Proofs.UserCopyPhysicalLift
import Kernel.Proofs.UserFaultQueueLoad

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open NetRun.DenialVisit (AtCut VisitInvariant)
open CopyGuard (WithBoundary WithNoEntry offTrace)
open SlotModel.FaultDispatch.RolesCut (through span_le)
open SlotModel.Kill (Family)
open Registry.PC.ReturnJournal (Extra)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a : PlatformState} {start j n : Nat} {T U : Check} {V : Resume.Post}

theorem KnownFacts.checkedPlan (facts : KnownFacts w e sig b T)
    (cut : AtCut VisitInvariant w e sig b start j a)
    (seen : ∃ t ≤ j, (traceWith e sig b t).cpu.CPL = 3)
    (dev : Assembly.Device w e sig b j a) (reg : RunService.Registration e sig b j a)
    (roles : ProcessRun.Roles (traceWith e sig b) j)
    (path : Resume.PlanCost e sig (WithNoEntry (Known T)) n j a V) :
    Resume.PlanCost e sig (CopyGuard.PhysicalTick VisitInvariant w e sig b) n j a V := by
  have marked := (offTrace path cut.actual cut.covered (fun s => s.2)).map
    (Q := WithBoundary e sig b (Known T)) (fun _ _ _ _ _ s => ⟨s.1.1,s.2⟩)
  have act := cut.actual
  subst a
  have hb := cut.boot
  refine CopyGuard.guardedUpdatePlan hb cut.covered dev reg cut.balance (cut.extra seen).calibrated
    cut.held marked (fun edge step => facts.check hb.1 hb.2.1 edge step.1) ?_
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

abbrev savedFilteredOrder {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {x : PlatformState} {i : Fin 16} {k : Nat} {ret : Addr} :=
  @CopyGuard.savedAtFiltered inferInstance w e sig k x ret i

end Kernel.Proofs.Direct.RunGuardCold

set_option maxRecDepth 8192
set_option maxHeartbeats 2300000

copy_plain_replay Kernel.Proofs.CopyFault [
  Kernel.Proofs.Direct.RunGuardCold.ReturnLog.savedAtFiltered => Kernel.Proofs.Direct.RunGuardCold.savedFilteredOrder,
  Kernel.Proofs.Direct.SlotModel.FaultDispatch.FaultLoaded.reloadReturn =>
    Kernel.Proofs.CopyChecked.Kernel.Proofs.Direct.SlotModel.FaultDispatch.FaultLoaded.reloadReturn
] in
  Kernel.Proofs.Direct.RunGuardCold.RestorePoint.savedKernelQueue
  Kernel.Proofs.Direct.RunGuardCold.RestorePoint.savedNullQueue
  Kernel.Proofs.Direct.RunGuardCold.RestorePoint.freshQueue
