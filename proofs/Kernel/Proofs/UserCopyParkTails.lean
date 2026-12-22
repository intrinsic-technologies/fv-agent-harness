import Kernel.Proofs.UserCopyParkArrive
import Kernel.Proofs.UserCopyParkIdle
import Kernel.Proofs.UserCopyPhysicalLive
import Kernel.Proofs.UserCopyNoEntryExit
import Kernel.Proofs.AssemblyQueueLanding
import Kernel.Proofs.AssemblyMatchedLanding

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.CopyGuard
open NetRun.DenialVisit
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.Assembly Kernel.Proofs.Direct.Assembly.Slice
open RunGuardCold (ParkLocal ParkedCaller)
open SlotModel.SysTransition (IssuedCall)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 480000

theorem QueueTail.answer (reload : QueueReloads) : QueueTail AnswerStop := by
  intro w e sig b k i l y cut stop old prior queue
  exact answerStopQueue reload cut stop old prior.1 prior.2 queue

theorem QueueTail.park (reload : QueueReloads) : QueueTail ParkStop := by
  intro w e sig b k i l y cut stop old prior queue
  have p : ParkedCaller w e sig b i l y := stop
  have facts := p.scan.parkFacts (by
    intro v eq
    obtain rfl := Option.some.inj eq
    exact (p.scan.blockedFacts p.blocked).2.1)
  exact scanQueue reload facts cut prior p.atSchedule old queue

theorem QueueTail.fresh (reload : QueueReloads) :
    QueueTail (fun w e sig b _ i => ExecFreshReady w e sig b i) := by
  intro w e sig b k i l y cut h old prior queue
  exact scanQueue reload h.parkFacts cut prior h.atSchedule old queue

theorem QueueTail.exited (reload : QueueReloads) : QueueTail ExitedStop := by
  rintro w e sig b k i l y cut ⟨scan,start,_⟩ old prior queue
  exact scanQueue reload (scan.parkFacts (fun _ eq => by contradiction)) cut prior start old queue

theorem QueueTail.exit (reload : QueueReloads) : QueueTail ExitStop := by
  intro w e sig b k i l y cut stop old prior queue
  have seen : ∃ t ≤ l, (traceWith e sig b t).cpu.CPL = 3 := by
    obtain ⟨⟨_,src,_,_,_,h⟩,_⟩ := stop
    have len := h.length
    exact ⟨k,by omega,src.user.cpu.ready.slot.user.cpl⟩
  apply (exitExitedQueue cut stop old prior queue).after
  rintro r f ⟨span,out,tr,loc,after⟩
  exact QueueTail.exited reload (i := i) (cut.advanceSeen seen span) out tr loc after

theorem QueueTail.blocking (reload : QueueReloads) (answer : QueueTail AnswerStop) :
    QueueTail MayPark := by
  rintro w e sig b k i l y cut (done | blocked) old prior queue
  · exact answer (i := i) cut done old prior queue
  exact QueueTail.park reload (i := i) cut blocked old prior queue

theorem QueueTail.exec (reload : QueueReloads) (answer : QueueTail AnswerStop) :
    QueueTail ExecStop := by
  rintro w e sig b k i l y cut (done | fresh | exited) old prior queue
  · exact answer (i := i) cut done old prior queue
  · exact QueueTail.fresh reload (i := i) cut fresh old prior queue
  exact QueueTail.exited reload (i := i) cut exited old prior queue

theorem QueueRow.arrive (reload : QueueReloads) {test : RowTest} {stop : RowPost}
    (head : QueueRow test stop) (tail : QueueTail stop)
    {w e sig b k i n ip} (entry : PhysicalEntry ServiceVisits w e sig b k i)
    (call : IssuedCall w e sig b k i n ip)
    (ok : test (regRax (traceWith e sig b k).cpu).toNat i (traceWith e sig b) k)
    (queue : QueueCut e sig b k (traceWith e sig b k)) :
    PhysicalPlan VisitInvariant w e sig b (fun l y =>
      NetRun.DenialVisit.Arrived w e sig b k l y ∧ ParkLocal (traceWith e sig b) l y ∧ QueueCut e sig b l y)
      (k+1) (traceWith e sig b (k+1)) := by
  have src := entry.backedVisit.forgetBacking
  apply finishScanQueue reload (fun span => src.cut span)
  obtain ⟨m,pos,path⟩ := head entry call ok queue
  have first : PhysicalPlan VisitInvariant w e sig b (fun l y =>
      Span e sig (PhysicalTick VisitInvariant w e sig b) (k+1) (traceWith e sig b (k+1)) l y ∧
      k+1+m ≤ l ∧ stop w e sig b k i l y ∧ Transfer (traceWith e sig b) k l ∧
      ParkLocal (traceWith e sig b) l y ∧ QueueCut e sig b l y) (k+1) (traceWith e sig b (k+1)) := ⟨m,pos,path.history⟩
  apply first.after
  rintro l y ⟨span,_,out,old,prior,after⟩
  exact tail (i := i) (src.cut (span.map fun _ _ _ _ _ t => t.1)) out old prior after

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {k : Nat}

theorem QueueRow.fromLive (reload : QueueReloads) {test : RowTest} {stop : RowPost}
    (head : QueueRow test stop) (tail : QueueTail stop)
    {i n ip} (entry : PhysicalEntry LiveQueueVisits w e sig b k i)
    (call : IssuedCall w e sig b k i n ip)
    (ok : test (regRax (traceWith e sig b k).cpu).toNat i (traceWith e sig b) k) :
    MatchedPlan VisitInvariant w e sig b (fun l y =>
      NetRun.DenialVisit.Arrived w e sig b k l y ∧ ParkLocal (traceWith e sig b) l y ∧ QueueCut e sig b l y)
      (k+1) (traceWith e sig b (k+1)) :=
  (head.arrive reload tail
    (LiveReplay.Checked.Kernel.Proofs.Direct.NetRun.DenialVisit.PhysicalEntry.serviceEntry entry)
    call ok (LiveReplay.Checked.Kernel.Proofs.Direct.NetRun.DenialVisit.PhysicalEntry.queue entry).1).matched

theorem MatchedRow.fromLive (reload : QueueReloads) {test : RowTest} {stop : RowPost}
    (head : MatchedRow test stop) (tail : QueueTail stop)
    {i n ip} (entry : PhysicalEntry LiveQueueVisits w e sig b k i)
    (call : IssuedCall w e sig b k i n ip)
    (ok : test (regRax (traceWith e sig b k).cpu).toNat i (traceWith e sig b) k) :
    MatchedPlan VisitInvariant w e sig b (fun l y =>
      NetRun.DenialVisit.Arrived w e sig b k l y ∧ ParkLocal (traceWith e sig b) l y ∧ QueueCut e sig b l y)
      (k+1) (traceWith e sig b (k+1)) := by
  have ent := LiveReplay.Checked.Kernel.Proofs.Direct.NetRun.DenialVisit.PhysicalEntry.serviceEntry entry
  have queue := LiveReplay.Checked.Kernel.Proofs.Direct.NetRun.DenialVisit.PhysicalEntry.queue entry
  have src := ent.backedVisit.forgetBacking
  obtain ⟨m,pos,path⟩ := head ent call ok queue
  have first : MatchedPlan VisitInvariant w e sig b (fun l y =>
      Span e sig (MatchedTick VisitInvariant w e sig b) (k+1) (traceWith e sig b (k+1)) l y ∧
      k+1+m ≤ l ∧ stop w e sig b k i l y ∧ Transfer (traceWith e sig b) k l ∧
      ParkLocal (traceWith e sig b) l y ∧ LiveQueueCut e sig b l y) (k+1) (traceWith e sig b (k+1)) :=
    ⟨m,pos,path.history⟩
  apply first.after
  rintro l y ⟨span,_,out,old,prior,after⟩
  have cut := src.matchedCut (span.map fun _ _ _ _ _ t => t.1)
  have seen : ∃ j ≤ l, (traceWith e sig b j).cpu.CPL = 3 :=
    ⟨k,cut.order,src.src.user.cpu.ready.slot.user.cpl⟩
  exact (finishScanQueue reload (fun path => cut.advanceSeen seen path)
    (tail (i := i) cut out old prior after.1)).matched

theorem trapFromLive (reload : QueueReloads) (row : QueueTrap) {v : Fin 16}
    (ent : PhysicalEntry LiveQueueVisits w e sig b k v)
    (trap : UserRun.AtTrap w sig (k+1) v (traceWith e sig b (k+1))) :
    MatchedPlan VisitInvariant w e sig b (fun l y =>
      NetRun.DenialVisit.Arrived w e sig b k l y ∧ ParkLocal (traceWith e sig b) l y ∧ QueueCut e sig b l y)
      (k+1) (traceWith e sig b (k+1)) := by
  have start := LiveReplay.Checked.Kernel.Proofs.Direct.NetRun.DenialVisit.PhysicalEntry.serviceEntry ent
  exact (finishScanQueue reload
    (fun h => start.backedVisit.forgetBacking.cut h)
    (row start trap
      (LiveReplay.Checked.Kernel.Proofs.Direct.NetRun.DenialVisit.PhysicalEntry.queue ent).1)).matched

theorem queueIdle (reload : QueueReloads)
    (cur : AtCut VisitInvariant w e sig b k k (traceWith e sig b k))
    (priv : (traceWith e sig b k).cpu.CPL = 0)
    (poll : queuePoll w e sig b k (traceWith e sig b k)) :
    MatchedPlan VisitInvariant w e sig b (fun l y =>
      NetRun.DenialVisit.Arrived w e sig b k l y ∧ ParkLocal (traceWith e sig b) l y ∧ QueueCut e sig b l y)
      k (traceWith e sig b k) := by
  apply PhysicalPlan.matched
  obtain ⟨p,prior,queue⟩ := poll
  rcases p with (empty | rejected) | wait
  · obtain ⟨n,pos,path⟩ := emptyIdleQueue cur prior empty queue
    refine ⟨n,pos,path.weaken ?_⟩
    rintro l y ⟨⟨still,ret,again⟩,loc⟩
    exact ⟨⟨.inr ⟨still.ctx.ready.core.priv,again.pc,.inl (.inl ⟨still,ret,again⟩)⟩,
      Transfer.ofParked priv (fun v => (empty.1.empty v).2)⟩,loc⟩
  · obtain ⟨n,pos,path⟩ := rejectedIdleQueue cur prior rejected queue
    refine ⟨n,pos,path.weaken ?_⟩
    rintro l y ⟨still,loc⟩
    exact ⟨⟨.inr ⟨still.1.ready.core.priv,still.2.pc,.inl (.inr still)⟩,
      Transfer.ofParked priv (fun v => (rejected.1.empty v).2)⟩,loc⟩
  have path := waitingIdleQueue cur prior wait queue
  obtain ⟨_,_,state⟩ := wait
  exact finishScanQueue reload (fun span => cur.advanceSeen state.seen span) path

end Kernel.Proofs.Direct.CopyGuard
