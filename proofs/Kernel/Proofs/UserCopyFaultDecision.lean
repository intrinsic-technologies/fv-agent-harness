import Kernel.Proofs.UserCopyFaultReap
import Kernel.Proofs.UserCopyPhysicalLift

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open NetRun.DenialVisit (AtCut VisitInvariant)
open CopyGuard (WithBoundary WithNoEntry offTrace)
open SlotModel.FaultDispatch.RolesCut (through span_le)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 440000
set_option pp.structureInstances false

variable {H : Invariant} {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b g a x y : PlatformState} {start j k n : Nat} {i : Fin 16} {o : StepObs} {V : Resume.Post}

theorem ReapCarry.checkedPlan (carry : ReapCarry H w e sig b g i j a)
    (cut : AtCut H w e sig b start j a)
    (seen : ∃ t ≤ j, (traceWith e sig b t).cpu.CPL = 3)
    (dev : Assembly.Device w e sig b j a) (reg : RunService.Registration e sig b j a)
    (roles : ProcessRun.Roles (traceWith e sig b) j)
    (path : Resume.PlanCost e sig (WithNoEntry (TrapReapOccupied w e sig g i)) n j a V) :
    Resume.PlanCost e sig (CopyGuard.PhysicalTick H w e sig b) n j a V := by
  have marked := (offTrace path cut.actual cut.covered (fun s => s.2)).map
    (Q := WithBoundary e sig b (TrapReapOccupied w e sig g i)) (fun _ _ _ _ _ s => ⟨s.1.1,s.2⟩)
  have act := cut.actual
  subst a
  have hb := cut.boot
  refine CopyGuard.guardedUpdatePlan hb cut.covered dev reg cut.balance
    (carry.calibrated (cut.extra seen)) cut.held marked
    (fun edge step => step.1.checks hb.1 edge) ?_
  intro t cov history edge step
  have fr := step.1.frame hb.1
  exact ⟨step.1.site hb edge,
    fun cal => cal.frame (Nat.le_succ t) (fr.accounts.mono fun _ hp => .inr (.inl hp)),
    fr.pid (reapRoles history hb.1 rfl cut.covered roles) (step.2.parents rfl rfl cov),
    carry.update cov history edge step⟩

end Kernel.Proofs.Direct.RunGuardCold

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Assembly.Slice (CheckedTick)
open NetRun.DenialVisit (QueueCut ServiceCut Waiting PhysicalEntry AtCut ServiceVisits
  VisitInvariant)
open SlotModel.FaultDispatch (ExitStack idle_scan)
open UserFault (Hardware)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 440000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y d f g : PlatformState} {k l m : Nat} {i : Fin 16} {ret : Addr}
  {v : Int} {hv : Hardware v}

theorem TrapExit.checkedDecisionQueue
    (exit : TrapExit w e sig b k (traceWith e sig b k) (traceWith e sig b (k+1)) i v hv l d)
    (ent : PhysicalEntry ServiceVisits w e sig b k i)
    (pre : Span e sig (CheckedTick w e sig b) (k+1) (traceWith e sig b (k+1)) l d)
    (bound : k+1 + SlotModel.FaultDispatch.cost v hv ≤ l)
    (prior : ParkLocal (traceWith e sig b) l d)
    (files : TrapFiles w e sig k (traceWith e sig b (k+1)) l d)
    (cut : AtCut VisitInvariant w e sig b k l d) (q : QueueCut e sig b l d) :
    ∃ n, 0 < n ∧ Resume.PlanCost e sig (CopyGuard.PhysicalTick VisitInvariant w e sig b) n l d (fun t z =>
      FaultDecision w e sig b k (traceWith e sig b k) (traceWith e sig b (k+1)) i
        (SlotModel.FaultDispatch.cost v hv + n) t z ∧
      FaultHistory w e sig b k (traceWith e sig b (k+1)) i t z ∧
      ParkLocal (traceWith e sig b) t z ∧ QueueCut e sig b t z) := by
  obtain ⟨n,pos,path⟩ := Kernel.Proofs.CopyReap.Kernel.Proofs.Direct.RunGuardCold.TrapExit.decisionOccupiedLocal exit ent.here ent.src pre bound prior files
  have user := ent.src.user.cpu.ready.slot.user.cpl
  obtain ⟨_,old⟩ := ent.src.user.system.channels
  have roles := (Assembly.recordHistory ent.src.user.system.roles old
    ⟨k,Nat.le_refl k,user⟩ (fun zero => by rw [user] at zero; contradiction)
    (Assembly.userRecords ent.log)).1
  have plan := (reapVisitCarry cut exit.device exit.registered).checkedPlan cut
    ⟨k,cut.order,user⟩ exit.device exit.registered (files.roles ent.here roles) (CopyGuard.NoPlan.history path)
  refine ⟨n,pos,plan.weaken ?_⟩
  rintro t z ⟨log,_,dec,hist,loc⟩
  have back : Frame FaultQueueBytes d.cpu.external (traceWith e sig b (k+1)).cpu.external :=
    fun p hp => (exit.queueFrame p hp).symm
  exact ⟨dec,hist,loc,TrapReapOccupied.queue log cut.boot q (back.trans dec.queueFrame)⟩

end Kernel.Proofs.Direct.RunGuardCold
