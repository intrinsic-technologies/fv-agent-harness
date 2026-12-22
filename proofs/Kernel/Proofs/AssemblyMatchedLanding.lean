import Kernel.Proofs.AssemblyMatchedHeads
import Kernel.Proofs.AssemblyLiveRows
import Kernel.Proofs.FsSyscallOpenQueue

variable [Kernel.Proofs.NetworkConfig]

live_queue SlotModel.FsRun.SysOpen.openQueue

namespace Kernel.Proofs.Direct.NetRun.DenialVisit
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.Assembly Kernel.Proofs.Direct.Assembly.Slice
open RunGuardCold (ParkLocal)
open SlotModel.SysTransition (IssuedCall)
open BootPair (VisitAt)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x : PlatformState} {k t : Nat} {V : Resume.Post}

def MatchedRow (accepts : RowTest) (stop : RowPost) : Prop :=
  ∀ {w e sig b k i n ip}, PhysicalEntry ServiceVisits w e sig b k i → IssuedCall w e sig b k i n ip →
    accepts (regRax (traceWith e sig b k).cpu).toNat i (traceWith e sig b) k →
    LiveQueueCut e sig b k (traceWith e sig b k) →
    MatchedPlan VisitInvariant w e sig b (fun l y =>
      stop w e sig b k i l y ∧ Transfer (traceWith e sig b) k l ∧
      ParkLocal (traceWith e sig b) l y ∧ LiveQueueCut e sig b l y)
      (k+1) (traceWith e sig b (k+1))

theorem MatchedPlan.queues (h : MatchedPlan ServiceVisits w e sig b V k x)
    (act : traceWith e sig b k = x) (cov : CoveredPrefix e sig b k)
    (finish : ∀ {l y}, V l y → LiveQueueCut e sig b l y) :
    MatchedPlan LiveQueueVisits w e sig b V k x := by
  obtain ⟨n,pos,path⟩ := h
  let T : Check := fun j a c o =>
    MatchedTick ServiceVisits w e sig b j a c o ∧ traceWith e sig b j = a
  have logged := path.onTrace (H := fun _ _ => True) (Q := T) act cov trivial
    (fun _ step atK _ _ => ⟨⟨step,atK⟩,trivial⟩)
  refine ⟨n,pos,(logged.mapTarget (Q := MatchedTick LiveQueueVisits w e sig b) ?_).weaken
    (fun out => out.1)⟩
  rintro j a c o _ ⟨tick,actual⟩ target
  refine ⟨tick.priv,tick.rest,tick.paired,tick.guard,tick.clock,tick.pid,?_⟩
  rintro ⟨held,old,_⟩
  have next := tick.carry ⟨held,old⟩
  refine ⟨next.1,next.2,?_⟩
  rintro (user | ⟨t,eq,user⟩)
  · rcases target with done | ⟨_,_,more,_⟩
    · exact finish done.1
    · rw [more.priv] at user
      contradiction
  · have same := Nat.succ.inj eq
    subst t
    rw [actual,tick.priv] at user
    contradiction

theorem MatchedPlan.queueLanding (cov : CoveredPrefix e sig b t)
    (h : MatchedPlan VisitInvariant w e sig b (fun l y =>
      Arrived w e sig b k l y ∧ ParkLocal (traceWith e sig b) l y ∧ LiveQueueCut e sig b l y) t (traceWith e sig b t)) :
    MatchedLanding liveQueuePoll LiveQueueVisits w e sig b k t := by
  have svc := h.service rfl cov (fun out _ => out.2.1.1)
  obtain ⟨n,pos,path⟩ := svc.queues rfl cov (fun out => out.2.2)
  refine ⟨n,pos,(path.map (Q := MatchedStep LiveQueueVisits w e sig b k) fun _ _ _ _ _ tick => tick.step).weaken ?_⟩
  rintro l y ⟨⟨visit,transfer⟩,loc⟩
  refine ⟨?_,transfer⟩
  rcases visit with user | ⟨priv,pc,poll⟩
  · exact .inl user
  exact .inr ⟨priv,pc,poll,loc⟩

theorem MatchedRow.arrive {test : RowTest} {stop : RowPost}
    (head : MatchedRow test stop) (tail : LiveQueueTail stop)
    {i n ip} (entry : PhysicalEntry ServiceVisits w e sig b k i)
    (call : IssuedCall w e sig b k i n ip)
    (ok : test (regRax (traceWith e sig b k).cpu).toNat i (traceWith e sig b) k)
    (queue : LiveQueueCut e sig b k (traceWith e sig b k)) :
    MatchedPlan VisitInvariant w e sig b (fun l y =>
      Arrived w e sig b k l y ∧ ParkLocal (traceWith e sig b) l y ∧ LiveQueueCut e sig b l y)
      (k+1) (traceWith e sig b (k+1)) := by
  have src := entry.backedVisit.forgetBacking
  obtain ⟨n,pos,path⟩ := head entry call ok queue
  have first : MatchedPlan VisitInvariant w e sig b (fun l y =>
      Span e sig (MatchedTick VisitInvariant w e sig b) (k+1) (traceWith e sig b (k+1)) l y ∧
      k+1+n ≤ l ∧ stop w e sig b k i l y ∧ Transfer (traceWith e sig b) k l ∧
      ParkLocal (traceWith e sig b) l y ∧ LiveQueueCut e sig b l y) (k+1) (traceWith e sig b (k+1)) :=
    ⟨n,pos,path.history⟩
  apply first.after
  rintro l y ⟨span,_,out,old,prior,after⟩
  have cut := src.matchedCut span
  have seen : ∃ j ≤ l, (traceWith e sig b j).cpu.CPL = 3 :=
    ⟨k,cut.order,src.src.user.cpu.ready.slot.user.cpl⟩
  exact (LiveReplay.Checked.Kernel.Proofs.Direct.RunGuardCold.finishScanQueue
    (fun path => cut.advanceSeen seen path)
    (tail (i := i) cut out old prior after)).matched

end Kernel.Proofs.Direct.NetRun.DenialVisit
