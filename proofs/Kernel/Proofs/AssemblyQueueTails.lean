import Kernel.Proofs.AssemblyQueueRow
import Kernel.Proofs.AssemblyQueueArrive
import Kernel.Proofs.ScheduleRunQueueScan
import Kernel.Proofs.VisitExitQueueTail

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.DenialVisit
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.Assembly Kernel.Proofs.Direct.Assembly.Slice
open RunGuardCold (ParkLocal ParkedCaller finishScanQueue)
open SlotModel.SysTransition (IssuedCall)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 480000

def QueueTail (stop : RowPost) : Prop :=
  ∀ {w e sig b k i l y}, AtCut VisitInvariant w e sig b k l y →
    stop w e sig b k i l y → Transfer (traceWith e sig b) k l → ParkLocal (traceWith e sig b) l y →
    QueueCut e sig b l y →
    PhysicalPlan VisitInvariant w e sig b (fun r f =>
      Scanned w e sig b k r f ∧ ParkLocal (traceWith e sig b) r f ∧ QueueCut e sig b r f) l y

theorem QueueTail.answer : QueueTail AnswerStop := by
  intro w e sig b k i l y cut stop old prior queue
  exact RunGuardCold.answerStopQueue cut stop old prior.1 prior.2 queue

theorem QueueTail.park : QueueTail ParkStop := by
  intro w e sig b k i l y cut stop old prior queue
  have p : ParkedCaller w e sig b i l y := stop
  have facts := p.scan.parkFacts (by
    intro v eq
    obtain rfl := Option.some.inj eq
    exact (p.scan.blockedFacts p.blocked).2.1)
  exact facts.scanQueue cut prior p.atSchedule old queue

theorem QueueTail.fresh :
    QueueTail (fun w e sig b _ i => ExecFreshReady w e sig b i) := by
  intro w e sig b k i l y cut h old prior queue
  exact h.parkFacts.scanQueue cut prior h.atSchedule old queue

theorem QueueTail.exited : QueueTail ExitedStop := by
  rintro w e sig b k i l y cut ⟨scan,start,_⟩ old prior queue
  exact (scan.parkFacts (fun _ eq => by contradiction)).scanQueue cut prior start old queue

theorem QueueTail.exit : QueueTail ExitStop := by
  intro w e sig b k i l y cut stop old prior queue
  have seen : ∃ t ≤ l, (traceWith e sig b t).cpu.CPL = 3 := by
    obtain ⟨⟨_,src,_,_,_,h⟩,_⟩ := stop
    have len := h.length
    exact ⟨k,by omega,src.user.cpu.ready.slot.user.cpl⟩
  apply (SlotModel.ProcessExit.VisitExitGroup.exitExitedQueue cut stop old prior queue).after
  rintro r f ⟨span,out,tr,loc,after⟩
  exact QueueTail.exited (i := i) (cut.advanceSeen seen span) out tr loc after

theorem QueueTail.blocking (answer : QueueTail AnswerStop) :
    QueueTail MayPark := by
  rintro w e sig b k i l y cut (done | blocked) old prior queue
  · exact answer (i := i) cut done old prior queue
  exact QueueTail.park (i := i) cut blocked old prior queue

theorem QueueTail.exec (answer : QueueTail AnswerStop) :
    QueueTail ExecStop := by
  rintro w e sig b k i l y cut (done | fresh | exited) old prior queue
  · exact answer (i := i) cut done old prior queue
  · exact QueueTail.fresh (i := i) cut fresh old prior queue
  exact QueueTail.exited (i := i) cut exited old prior queue

theorem QueueRow.arrive {test : RowTest} {stop : RowPost}
    (head : QueueRow test stop) (tail : QueueTail stop)
    {w e sig b k i n ip} (entry : PhysicalEntry ServiceVisits w e sig b k i)
    (call : IssuedCall w e sig b k i n ip)
    (ok : test (regRax (traceWith e sig b k).cpu).toNat i (traceWith e sig b) k)
    (queue : QueueCut e sig b k (traceWith e sig b k)) :
    PhysicalPlan VisitInvariant w e sig b (fun l y =>
      Arrived w e sig b k l y ∧ ParkLocal (traceWith e sig b) l y ∧ QueueCut e sig b l y)
      (k+1) (traceWith e sig b (k+1)) := by
  have src := entry.backedVisit.forgetBacking
  apply finishScanQueue (fun span => src.cut span)
  obtain ⟨m,pos,path⟩ := head entry call ok queue
  have first : PhysicalPlan VisitInvariant w e sig b (fun l y =>
      Span e sig (PhysicalTick VisitInvariant w e sig b) (k+1) (traceWith e sig b (k+1)) l y ∧
      k+1+m ≤ l ∧ stop w e sig b k i l y ∧ Transfer (traceWith e sig b) k l ∧
      ParkLocal (traceWith e sig b) l y ∧ QueueCut e sig b l y) (k+1) (traceWith e sig b (k+1)) := ⟨m,pos,path.history⟩
  apply first.after
  rintro l y ⟨span,_,out,old,prior,after⟩
  exact tail (i := i) (src.cut span) out old prior after

end Kernel.Proofs.Direct.NetRun.DenialVisit
