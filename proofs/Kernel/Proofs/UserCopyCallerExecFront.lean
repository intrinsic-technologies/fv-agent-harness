import Kernel.Proofs.UserCopyCallerExecPhysical
import Kernel.Proofs.UserCopyCallerExecDecision
import Kernel.Proofs.UserCopyPhysicalLive
import Kernel.Proofs.UserCopyNoEntryRule
import Kernel.Proofs.AssemblyExecLive

variable [Kernel.Proofs.NetworkConfig]

set_option maxRecDepth 24000
set_option maxHeartbeats 6000000
copy_row_replay [] in Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.refusalPlanQ

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.NetRun.DenialVisit
open Kernel.Proofs.Direct.SlotModel.SysTransition (IssuedCall AtDispatchEntry PidStep)
open Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre (ExecSpan PreCheckS PreResult outsidePre)
open Assembly.Slice (AnswerStop ExecClosed)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c : PlatformState} {i : Fin 16} {j k l n : Nat} {ip : Addr}

def CheckedFront (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j : Nat) (i : Fin 16) (ip : Addr) : Resume.Post := fun t d =>
  ExecLiveResult w e sig b j i t d ∨
    (CopyGuard.Active (traceWith e sig b) i t ∧ ExecFrontPost w e sig b j i ip t d)

theorem afterDecisionChecked
    (entry : PhysicalEntry ServiceVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (src : LiveQueueCut e sig b j (traceWith e sig b j))
    (pre : Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a)
    (ent : AtDispatchEntry w e sig b j i ip k a)
    (nr : (regRax (traceWith e sig b j).cpu).toNat = 23)
    (path : ExecSpan w e sig b k a l c)
    (long : j+1+1 ≤ l)
    (active : CopyGuard.Active (traceWith e sig b) i l)
    (result : PreResult w e i a l c)
    (steps : Span e sig (PhysicalTick VisitInvariant w e sig b) (j+1) (traceWith e sig b (j+1)) l c)
    (guarded : Span e sig (RunService.GuardedCpu w e sig) (j+1) (traceWith e sig b (j+1)) l c) :
    ∃ cost, Resume.PlanCost e sig (CopyGuard.PhysicalTick VisitInvariant w e sig b) cost l c
      (CheckedFront w e sig b j i ip) := by
  have hb := entry.here.boot
  obtain ⟨u,route,_,other,sel,_,failed|ok⟩ := result
  · obtain ⟨z,v,mt,fail,nb,kept⟩ := failed
    have tail := Kernel.Proofs.CopyFree.Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.refusalPlanQ
      (l := l) hb.2.1 ent route fail kept nb sel (path.data.ordinary ent.data) mt
    have cut := entry.backedVisit.forgetBacking.cut steps
    have reply := CopyGuard.offTrace (CopyGuard.NoPlan.history tail) cut.actual cut.covered
      (fun hit => hit.2)
    have checked := reply.map (Q := CopyGuard.WithBoundary e sig b (PreCheckS i w e sig))
      fun _ _ _ _ _ hit => ⟨.inl (.inl hit.1.1),hit.2⟩
    have plan := Kernel.Proofs.CopyPlan.Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.PreCheckS.physical
      (test := fun env signals t _ => CopyGuard.Boundary env signals b t) (i := i)
      cut ⟨j,cut.order,entry.src.user.cpu.ready.slot.user.cpl⟩
      (ExecPre.execOrigin entry guarded) path.memory checked
    refine ⟨23,CopyGuard.Caller.PlanCost.weaken (CopyGuard.Caller.PlanCost.history plan) ?_⟩
    rintro t d ⟨phys,_,⟨span,_,answer,fr,_⟩,time,_,rest⟩
    have all := path.refusal hb.1 span
    have ready := mixedAnswerReady entry call pre ent all answer fr (by omega)
    have priv := answer.selected.ready.core.priv
    have transfer := refusalTransfer ent nr (all.fresh.traced ent.state ent.covered).2.1 priv fr
    have front : ExecFrontPost w e sig b j i ip t d :=
      ⟨guarded.trans rest,fr,.inl ⟨⟨_,ready⟩,transfer,priv,_,_,ent⟩⟩
    exact .inl (front.refusedQ entry src (front.progress (steps.trans phys))
      ⟨_,ready⟩ transfer priv ent)
  · obtain ⟨ready,inode,kept⟩ := ok
    have frame := ExecPre.outsideFromStack ent route kept
    have input := mixedCommitInput entry call pre ent path sel frame long ⟨_,_,ready⟩ nr
    have reply := ExecPre.commitReplyWords ent route kept
    exact ⟨0,.here (.inr ⟨active,guarded,frame,.inr ⟨input,other,inode,input.replyWords reply⟩⟩)⟩

theorem execAtDispatchChecked
    (entry : PhysicalEntry ServiceVisits w e sig b k i)
    (call : IssuedCall w e sig b k i n ip)
    (src : LiveQueueCut e sig b k (traceWith e sig b k))
    (nr : (regRax (traceWith e sig b k).cpu).toNat = 23)
    (cap : ¬ ExecClosed i (traceWith e sig b) k)
    (ent : AtDispatchEntry w e sig b k i ip j a)
    (pre : Span e sig (PidStep w e sig) (k+1) (traceWith e sig b (k+1)) j a)
    (phys : Span e sig (PhysicalTick VisitInvariant w e sig b) (k+1) (traceWith e sig b (k+1)) j a)
    (guarded : Span e sig (RunService.GuardedCpu w e sig) (k+1) (traceWith e sig b (k+1)) j a) :
    CopyGuard.PhysicalPlan VisitInvariant w e sig b (CheckedFront w e sig b k i ip) j a := by
  have hb := entry.here.boot
  have mem := entry.here.restricted
  have prefixSteps : Span e sig (RunGuardCold.Fresh.Tick w e sig b) (k+1)
      (traceWith e sig b (k+1)) j a := pre.map fun _ _ _ _ _ hit => .inl hit
  have hm : restricted w a.cpu.external :=
    prefixSteps.fold (fun _ d => restricted w d.cpu.external) mem
      fun _ _ _ _ prev _ hit =>
        prev.frame ((hit.park hb.1).1.1.step.frame.mono fun _ hp => .inr (.inr hp))
  have reg : regRax (traceWith e sig b k).cpu = 23 := BitVec.eq_of_toNat_eq (by rw [nr]; rfl)
  obtain ⟨cost,pos,run⟩ := ExecPre.dispatchDecisionU hb.2.1 (kernelHandler hb.2.1)
    entry.src call mem pre ent reg cap
  have at0 := entry.backedVisit.forgetBacking.cut phys
  have decision := Kernel.Proofs.CopyPlan.Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.PreCheckS.physical
    (test := fun env signals t _ => CopyGuard.Boundary env signals b t) (i := i)
    at0 ⟨k,at0.order,entry.src.user.cpu.ready.slot.user.cpl⟩
    (ExecPre.execOrigin entry guarded) hm run
  suffices ∃ m, Resume.PlanCost e sig (CopyGuard.PhysicalTick VisitInvariant w e sig b) (cost+m) j a
      (CheckedFront w e sig b k i ip) by
    obtain ⟨m,plan⟩ := this
    exact ⟨cost+m,by omega,plan⟩
  apply RunGuardCold.Cost.bindVariable (CopyGuard.Caller.PlanCost.history decision)
  rintro l c ⟨path,_,⟨active,out⟩,time,span,guard⟩
  have lo := pre.fold (fun q _ => k+1 ≤ q) (Nat.le_refl _) (fun _ _ _ _ h _ _ => Nat.le.step h)
  exact afterDecisionChecked entry call src pre ent nr span (by omega) active out
    (phys.trans path) (guarded.trans guard)

theorem execFrontChecked
    (entry : PhysicalEntry ServiceVisits w e sig b k i)
    (call : IssuedCall w e sig b k i n ip)
    (src : LiveQueueCut e sig b k (traceWith e sig b k))
    (nr : (regRax (traceWith e sig b k).cpu).toNat = 23)
    (cap : ¬ ExecClosed i (traceWith e sig b) k) :
    CopyGuard.PhysicalPlan VisitInvariant w e sig b (CheckedFront w e sig b k i ip)
      (k+1) (traceWith e sig b (k+1)) := by
  obtain ⟨cost,run⟩ := ExecPre.dispatchPhysicalU entry call
  obtain ⟨m,pos,plan⟩ := ProcessExit.bindPositive (S := CheckedFront w e sig b k i ip)
    run.history fun out =>
      execAtDispatchChecked entry call src nr cap out.2.2.1 out.2.2.2.1
        (out.1.map fun _ _ _ _ _ hit => hit.1) out.2.2.2.2
  exact ⟨cost+m,by omega,plan⟩

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
