import Kernel.Proofs.UserCopyFaultLanding
import Kernel.Proofs.UserCopyFaultScan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open NetRun.DenialVisit (AtCut)
open CopyGuard (WithBoundary WithNoEntry offTrace)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {H : Invariant} {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x : PlatformState} {start k cost : Nat} {T : Check} {V : Resume.Post} {v : Fin 16}

theorem SegCarry.checkedPlan (carry : SegCarry H T w e sig b k x) (facts : TickFacts w e sig b T)
    (cut : AtCut H w e sig b start k x) (seen : ∃ t ≤ k, (traceWith e sig b t).cpu.CPL = 3)
    (dev : Assembly.Device w e sig b k x) (reg : RunService.Registration e sig b k x)
    (path : Resume.PlanCost e sig (WithNoEntry T) cost k x V) :
    Resume.PlanCost e sig (CopyGuard.PhysicalTick H w e sig b) cost k x V := by
  have marked := (offTrace path cut.actual cut.covered (fun s => s.2)).map
    (Q := WithBoundary e sig b T) (fun _ _ _ _ _ s => ⟨s.1.1,s.2⟩)
  have act := cut.actual
  subst x
  have hb := cut.boot
  refine CopyGuard.guardedUpdatePlan hb cut.covered dev reg cut.balance
    (carry.calibrated (cut.extra seen)) cut.held marked (fun edge step => facts.check hb.1 edge step) ?_
  intro t cov span edge step
  exact facts.update hb edge step (carry.update cov span edge step)

end Kernel.Proofs.Direct.RunGuardCold

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Assembly.Slice (CheckedTick)
open NetRun.DenialVisit (PhysicalEntry ServiceVisits VisitInvariant VisitUserCut QueueCut
  Scanned)
open UserFault (Hardware)
open CopyGuard (PhysicalPlan)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {k : Nat} {i : Fin 16}

theorem PhysicalEntry.checkedTrapQueue (ent : PhysicalEntry ServiceVisits w e sig b k i)
    (land : UserRun.AtTrap w sig (k+1) i (traceWith e sig b (k+1)))
    (queue : QueueCut e sig b k (traceWith e sig b k)) :
    ∃ (v : Int) (hv : Hardware v), PhysicalPlan VisitInvariant w e sig b (fun l d =>
      TrapExit w e sig b k (traceWith e sig b k) (traceWith e sig b (k+1)) i v hv l d ∧
      Span e sig (CheckedTick w e sig b) (k+1) (traceWith e sig b (k+1)) l d ∧
      k+1 + SlotModel.FaultDispatch.cost v hv ≤ l ∧ ParkLocal (traceWith e sig b) l d ∧
      (∃ j c, Span e sig (LandFiles w e sig) (k+1) (traceWith e sig b (k+1)) j c ∧
        Span e sig (DispatchFiles w e sig) j c l d) ∧ QueueCut e sig b l d)
      (k+1) (traceWith e sig b (k+1)) := by
  have p := ent.here
  have src := ent.src
  have hb := p.boot
  obtain ⟨v,hv,pos,plan⟩ := Kernel.Proofs.CopyFault.Kernel.Proofs.Direct.RunGuardCold.registeredTrapLeaf p src ent.tr land
  obtain ⟨dev,reg⟩ := src.user.system.device.transition p.boot ent.tr src.registered
  have entV := ent.backedVisit.forgetBacking
  have cut := entV.cut (.zero _ _)
  have user := src.user.cpu.ready.slot.user.cpl
  have seen : ∃ t ≤ k+1, (traceWith e sig b t).cpu.CPL = 3 := ⟨k,Nat.le_succ k,user⟩
  have userCut : VisitUserCut e sig b (k+1) (traceWith e sig b (k+1)) := .inr ⟨k,rfl,user⟩
  have hV : VisitInvariant w e sig b (k+1) (traceWith e sig b (k+1)) := entV.current.2
  have readyY : RankedVisitInputs (traceWith e sig b (k+1)) :=
    ⟨hV.dormant userCut,fun up => (hV.posted up).2.2 userCut⟩
  have lifted := (trapLeafFacts.visitCarry trapLeafEnd cut dev reg).checkedPlan
    trapLeafFacts cut seen dev reg (CopyGuard.NoPlan.history plan)
  refine ⟨v,hv,_,pos,lifted.weaken ?_⟩
  rintro l d ⟨span,lo,exit,j,c,landSpan,dispSpan⟩

  have guarded := span.map fun _ _ _ _ edge s => (trapLeafFacts.check (b := b) hb.1 edge s).2
  have checked := span.map fun _ _ _ _ edge s => (trapLeafFacts.check (b := b) hb.1 edge s).1.1.1
  have roles : Frame ProcessRun.RoleBytes (traceWith e sig b (k+1)).cpu.external d.cpu.external :=
    span.fold (fun _ c => Frame ProcessRun.RoleBytes (traceWith e sig b (k+1)).cpu.external
      c.cpu.external) (.refl _) fun _ _ _ _ prev _ s => prev.trans ((trapLeafFacts (b := b)).roles s)
  refine ⟨exit,checked,lo,
    ⟨(ServiceRoles.frame roles).kernel ent.serviceCut rfl p.covered span (fun s => trapLeafEnd s)
      exit.serviceSaved,
    readyY.after ((ReapMemory.ofFrame exit.reapStable).endpoint hb rfl guarded)⟩,
    ⟨j,c,landSpan.map fun _ _ _ _ _ s => landFiles s,dispSpan.map fun _ _ _ _ _ s => dispatchFiles s⟩,
    (queue.entry ent).quiet hb guarded (fun s => s.toQuietCpu)
      (exit.queueFrame.mono fun _ hp => .inl hp) (exit.queueFrame.mono fun _ hp => .inr hp)⟩

theorem _root_.Kernel.Proofs.Direct.CopyGuard.userFaultQueueTrap : CopyGuard.QueueTrap := by
  intro w e sig b k i ent land queue
  obtain ⟨v,hv,n,pos,plan⟩ := PhysicalEntry.checkedTrapQueue ent land queue
  have entV := ent.backedVisit.forgetBacking
  obtain ⟨m,joined⟩ := Cost.bindVariable plan.history (S := fun t z =>
      Scanned w e sig b k t z ∧ ParkLocal (traceWith e sig b) t z ∧ QueueCut e sig b t z) (by
    rintro l d ⟨span,_,exit,pre,bound,prior,files,qD⟩
    obtain ⟨c,_,tail⟩ := exit.checkedScanQueue ent pre bound prior files (CopyGuard.PhysicalEntry.cut entV span) qD
    exact ⟨c,tail⟩)
  exact ⟨n+m,by omega,joined⟩

end Kernel.Proofs.Direct.RunGuardCold
