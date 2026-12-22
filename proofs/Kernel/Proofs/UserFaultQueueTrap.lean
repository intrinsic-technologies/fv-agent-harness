import Kernel.Proofs.UserFaultQueueLoad
import Kernel.Proofs.RunGuardPhysicalFaultQueue

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Assembly.Slice (CheckedTick)
open NetRun.DenialVisit (PhysicalEntry PhysicalPlan ServiceVisits VisitInvariant VisitUserCut QueueCut
  Scanned)
open UserFault (Hardware)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {k : Nat} {i : Fin 16}

theorem PhysicalEntry.trapIngressQueue (ent : PhysicalEntry ServiceVisits w e sig b k i)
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
  obtain ⟨v,hv,pos,plan⟩ := registeredTrapLeaf p src ent.tr land
  obtain ⟨dev,reg⟩ := src.user.system.device.transition p.boot ent.tr src.registered
  have entV := ent.backedVisit.forgetBacking
  have cut := entV.cut (.zero _ _)
  have user := src.user.cpu.ready.slot.user.cpl
  have seen : ∃ t ≤ k+1, (traceWith e sig b t).cpu.CPL = 3 := ⟨k,Nat.le_succ k,user⟩
  have userCut : VisitUserCut e sig b (k+1) (traceWith e sig b (k+1)) := .inr ⟨k,rfl,user⟩
  have hV : VisitInvariant w e sig b (k+1) (traceWith e sig b (k+1)) := entV.current.2
  have readyY : RankedVisitInputs (traceWith e sig b (k+1)) :=
    ⟨hV.dormant userCut,fun up => (hV.posted up).2.2 userCut⟩
  have lifted := trapLeafFacts.visitPlan trapLeafEnd cut seen dev reg plan.history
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

theorem userFaultQueueTrap : NetRun.DenialVisit.QueueTrap := by
  intro w e sig b k i ent land queue
  obtain ⟨v,hv,n,pos,plan⟩ := PhysicalEntry.trapIngressQueue ent land queue
  have entV := ent.backedVisit.forgetBacking
  obtain ⟨m,joined⟩ := Cost.bindVariable plan.history (S := fun t z =>
      Scanned w e sig b k t z ∧ ParkLocal (traceWith e sig b) t z ∧ QueueCut e sig b t z) (by
    rintro l d ⟨span,_,exit,pre,bound,prior,files,qD⟩
    obtain ⟨c,_,tail⟩ := exit.scanQueue ent pre bound prior files (entV.cut span) qD
    exact ⟨c,tail⟩)
  exact ⟨n+m,by omega,joined⟩

end Kernel.Proofs.Direct.RunGuardCold
