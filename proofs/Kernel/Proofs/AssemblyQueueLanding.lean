import Kernel.Proofs.AssemblyQueueTails
import Kernel.Proofs.AssemblyQueueVisits
import Kernel.Proofs.ScheduleRunIdleQueue
import Kernel.Proofs.ScheduleRunQueueIdleWait

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.DenialVisit
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.Assembly Kernel.Proofs.Direct.Assembly.Slice
open RunGuardCold (ParkLocal finishScanQueue)
open SlotModel.SysTransition (IssuedCall)
open BootPair (VisitAt)
open DeferredTx (Retained)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 390000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {k t : Nat}

def queuePoll : Invariant := fun w e sig b k x =>
  familyPoll w e sig b k x ∧ ParkLocal (traceWith e sig b) k x ∧ QueueCut e sig b k x

theorem PhysicalPlan.queueLanding (cov : CoveredPrefix e sig b t)
    (h : PhysicalPlan VisitInvariant w e sig b (fun l y =>
      Arrived w e sig b k l y ∧ ParkLocal (traceWith e sig b) l y ∧ QueueCut e sig b l y) t (traceWith e sig b t)) :
    ToLanding queuePoll QueueVisits w e sig b k t := by
  have svc := h.service rfl cov (fun out _ => out.2.1.1)
  obtain ⟨n,pos,path⟩ := svc.queues rfl cov (fun out => out.2.2)
  refine ⟨n,pos,(path.map (Q := PhysicalStep QueueVisits w e sig b k) fun _ _ _ _ _ tick => tick.step).weaken ?_⟩
  rintro l y ⟨⟨visit,transfer⟩,loc⟩
  refine ⟨?_,transfer⟩
  rcases visit with user | ⟨priv,pc,poll⟩
  · exact .inl user
  exact .inr ⟨priv,pc,poll,loc⟩

theorem QueueRow.landing {test : RowTest} {stop : RowPost}
    (head : QueueRow test stop) (tail : QueueTail stop)
    {i n ip} (entry : PhysicalEntry QueueVisits w e sig b k i)
    (call : IssuedCall w e sig b k i n ip)
    (ok : test (regRax (traceWith e sig b k).cpu).toNat i (traceWith e sig b) k) :
    ToLanding queuePoll QueueVisits w e sig b k (k+1) :=
  PhysicalPlan.queueLanding entry.here.covered
    (head.arrive tail entry.serviceEntry call ok entry.queue)

theorem queueIdle (hb : Booted pin w e b) (cov : CoveredPrefix e sig b (k+1))
    (priv : (traceWith e sig b k).cpu.CPL = 0)
    (_pc : (traceWith e sig b k).cpu.RIP = Kernel.Spec.PinnedKernel.pinnedKernel.idlePollRip)
    (poll : queuePoll w e sig b k (traceWith e sig b k)) (bal : Ledger w e sig b k)
    (clock : ClockCut e sig b k (traceWith e sig b k)) (pid : PidCut (traceWith e sig b) k)
    (held : Retained w (traceWith e sig b) (obsWith e sig b) k)
    (prev : (∃ j ≤ k, (traceWith e sig b j).cpu.CPL = 3) →
      QueueVisits w e sig b k (traceWith e sig b k)) :
    ToLanding queuePoll QueueVisits w e sig b k k := by
  have cur : AtCut VisitInvariant w e sig b k k (traceWith e sig b k) :=
    ⟨hb,Nat.le_refl _,rfl,cov.mono (Nat.le_succ _),bal,clock,pid,held,fun seen => (prev seen).1.1.1⟩
  apply PhysicalPlan.queueLanding cur.covered
  obtain ⟨p,prior,queue⟩ := poll
  rcases p with (empty | rejected) | wait
  · obtain ⟨n,pos,path⟩ := RunGuardCold.emptyIdleQueue cur prior empty queue
    refine ⟨n,pos,path.weaken ?_⟩
    rintro l y ⟨⟨still,ret,again⟩,loc⟩
    exact ⟨⟨.inr ⟨still.ctx.ready.core.priv,again.pc,.inl (.inl ⟨still,ret,again⟩)⟩,
      Transfer.ofParked priv (fun v => (empty.1.empty v).2)⟩,loc⟩
  · obtain ⟨n,pos,path⟩ := RunGuardCold.rejectedIdleQueue cur prior rejected queue
    refine ⟨n,pos,path.weaken ?_⟩
    rintro l y ⟨still,loc⟩
    exact ⟨⟨.inr ⟨still.1.ready.core.priv,still.2.pc,.inl (.inr still)⟩,
      Transfer.ofParked priv (fun v => (rejected.1.empty v).2)⟩,loc⟩
  have path := RunGuardCold.waitingIdleQueue cur prior wait queue
  obtain ⟨_,_,state⟩ := wait
  exact finishScanQueue (fun span => cur.advanceSeen state.seen span) path

end Kernel.Proofs.Direct.NetRun.DenialVisit
