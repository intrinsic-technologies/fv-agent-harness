import Kernel.Proofs.UserCopyParkChoose
import Kernel.Proofs.UserCopyParkQueue
import Kernel.Proofs.UserCopyParkCases
import Kernel.Proofs.AssemblyQueueArrive

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.CopyGuard
open RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open NetRun.DenialVisit (VisitInvariant AtCut WaitSlotAt Transfer
  ServiceParent Scanned QueueCut)
open SlotModel.Schedule (roundSlot)
open SlotModel.SysTransition (procWord)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 660000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x : PlatformState} {u : Option (Fin 16)} {ret : Addr}
  {start k first n : Nat} {idle flag : Bool}

theorem advanceQueue (reload : QueueReloads) {j m l : Nat} {a y : PlatformState}
    (p : ParkHandler w e sig b u ret idle first n flag k x j a)
    (cut : AtCut VisitInvariant w e sig b start l y)
    (prior : ParkLocal (traceWith e sig b) l y)
    (prev : ParkPrefix first n x.cpu.external)
    (out : ParkReturn w e sig b u ret idle flag (procWord (roundSlot first n) x.cpu.external 14)
      j a m l y) (queue : QueueCut e sig b l y) :
    PhysicalPlan VisitInvariant w e sig b (fun t z =>
      ParkLocalNext w e sig b x k n t z ∧ QueueCut e sig b t z) l y := by
  apply parkContinue cut out.facts.seen (advanceQueueCut p cut prior prev out queue)
  rintro t z now time ⟨⟨⟨stop,keep,priv⟩,moved⟩,next⟩
  rcases stop with done | ⟨_,_,_,_,_,facts,limit,run,pop⟩
  · exact ⟨0,.here ⟨⟨⟨done,keep.kernel p.entry.facts.actual priv⟩,moved⟩,next⟩⟩
  have early := p.elapsed
  have elapsed := out.elapsed
  obtain ⟨_,_,tail⟩ := popAnswerQueue reload (n := n) facts now moved
    p.entry.facts.actual (by omega) limit keep run pop next
  exact ⟨_,tail⟩

theorem resumeQueue (reload : QueueReloads)
    (cut : AtCut VisitInvariant w e sig b start k x)
    (p : ParkEntry w e sig b u ret idle first n flag k x)
    (prev : ParkPrefix first n x.cpu.external)
    (old : Transfer (traceWith e sig b) start k)
    (prior : ParkLocal (traceWith e sig b) k x) (queue : QueueCut e sig b k x) :
    PhysicalPlan VisitInvariant w e sig b (fun t z =>
      NetRun.DenialVisit.Arrived w e sig b start t z ∧ ParkLocal (traceWith e sig b) t z ∧
      QueueCut e sig b t z) k x := by
  obtain ⟨fuel,eq⟩ : ∃ f, 16 * alive x + (16 - n) = f := ⟨_,rfl⟩
  induction fuel using Nat.strongRecOn generalizing u ret idle first n flag k x with
  | ind fuel ih =>
    obtain ⟨d,pos,head⟩ := dispatchQueuePlan prior.1 p cut parkVisitCarry queue
    have startPlan : PhysicalPlan VisitInvariant w e sig b (fun j a =>
        Span e sig (PhysicalTick VisitInvariant w e sig b) k x j a ∧ k+d ≤ j ∧
        Active (traceWith e sig b) (roundSlot first n) j ∧
        ParkHandler w e sig b u ret idle first n flag k x j a ∧
        WaitSlotAt (roundSlot first n) a ∧
        (roundSlot first n = 0 →
          (procWord (roundSlot first n) x.cpu.external 14).toNat ∈ [0,1,2,3,30] →
          Transport.blockedRetry FsRun.lm pin (traceWith e sig b) j) ∧ QueueCut e sig b j a) k x :=
      ⟨d,pos,head.history⟩
    apply startPlan.after
    rintro j a ⟨checked,_,active,entry,slot,service,atEntry⟩
    have path := checked.map (Q := NetRun.DenialVisit.PhysicalTick VisitInvariant w e sig b)
      fun _ _ _ _ _ s => s.1
    have here := cut.advanceSeen p.facts.seen path
    have mid := prior.dispatch cut path entry
    have parent := mid.1.parent
    rw [entry.facts.actual] at parent
    obtain ⟨m,positive,body⟩ := retryQueueDispatcher here active entry prev slot service mid.2 parent atEntry
    have run : PhysicalPlan VisitInvariant w e sig b (fun l y =>
        Span e sig (WithBoundary e sig b (PhysicalParkTick VisitInvariant w e sig b)) j a l y ∧ j+m ≤ l ∧
        ParkReturn w e sig b u ret idle flag (procWord (roundSlot first n) x.cpu.external 14)
          j a m l y ∧ ServiceParent y.cpu.external ∧ RankedVisitInputs y ∧ QueueCut e sig b l y) j a :=
      ⟨m,positive,body.history.map fun _ _ _ _ _ tick => ⟨tick.1.1,tick.2⟩⟩
    apply run.after
    rintro l y ⟨log,_,out,afterParent,ready,atReturn⟩
    have phys := log.map (Q := NetRun.DenialVisit.PhysicalTick VisitInvariant w e sig b)
      fun _ _ _ _ _ tick => tick.1.1
    have moved := here.advanceSeen entry.facts.seen phys
    have result := mid.returned here phys out afterParent ready
    apply parkContinue moved out.facts.seen (advanceQueue reload entry moved result prev out atReturn)
    rintro t z now time ⟨⟨⟨next,answers⟩,localNext⟩,atNext⟩
    have tm := entry.elapsed
    have elapsed := out.elapsed
    have transfer := p.transferAnswer cut.order (by omega) now.actual old answers
    rcases next with visit | ⟨u',ret',idle',first',r,flag',hit,miss,progress⟩
    · exact ⟨0,.here ⟨⟨visit,transfer⟩,localNext,atNext⟩⟩
    have smaller : 16 * alive z + (16 - r) < fuel := by
      have bound := p.lt
      have bound' := hit.lt
      omega
    obtain ⟨_,_,tail⟩ := ih _ smaller now hit miss transfer localNext atNext rfl
    exact ⟨_,tail⟩

theorem finishScanQueue (reload : QueueReloads)
    (cut : ∀ {l y}, Span e sig (NetRun.DenialVisit.PhysicalTick VisitInvariant w e sig b) k x l y →
      AtCut VisitInvariant w e sig b start l y)
    (h : PhysicalPlan VisitInvariant w e sig b (fun l y =>
      Scanned w e sig b start l y ∧ ParkLocal (traceWith e sig b) l y ∧ QueueCut e sig b l y) k x) :
    PhysicalPlan VisitInvariant w e sig b (fun l y =>
      NetRun.DenialVisit.Arrived w e sig b start l y ∧ ParkLocal (traceWith e sig b) l y ∧ QueueCut e sig b l y) k x := by
  obtain ⟨n,pos,path⟩ := h
  suffices ∃ m, Resume.PlanCost e sig (PhysicalTick VisitInvariant w e sig b) (n+m) k x
      (fun l y => NetRun.DenialVisit.Arrived w e sig b start l y ∧ ParkLocal (traceWith e sig b) l y ∧ QueueCut e sig b l y) by
    obtain ⟨m,plan⟩ := this
    exact ⟨n+m,by omega,plan⟩
  apply Cost.bindVariable path.history
  rintro l y ⟨span,_,⟨stop,transfer⟩,prior,queue⟩
  rcases stop with visit | ⟨u,ret,idle,first,num,flag,entry,pre⟩
  · exact ⟨0,.here ⟨⟨visit,transfer⟩,prior,queue⟩⟩
  obtain ⟨m,_,plan⟩ := resumeQueue reload (cut (span.map fun _ _ _ _ _ s => s.1)) entry pre transfer prior queue
  exact ⟨m,plan⟩

end Kernel.Proofs.Direct.CopyGuard
