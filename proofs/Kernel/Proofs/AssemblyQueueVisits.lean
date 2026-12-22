import Kernel.Proofs.AssemblyQueueStart
import Kernel.Proofs.AssemblyServiceRows

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.DenialVisit
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.Assembly Kernel.Proofs.Direct.Assembly.Slice
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 380000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x : PlatformState} {k : Nat} {i : Fin 16} {V : Resume.Post}

def QueueVisits : Invariant := fun w e sig b k x =>
  ServiceVisits w e sig b k x ∧ (VisitUserCut e sig b k x → QueueCut e sig b k x)

theorem PhysicalEntry.serviceEntry (h : PhysicalEntry QueueVisits w e sig b k i) :
    PhysicalEntry ServiceVisits w e sig b k i :=
  ⟨h.start,h.src,h.tr,h.log,h.here,h.before,h.balance,h.calibrated,h.pid,
    ⟨h.prior.1,h.prior.2.1⟩,⟨h.current.1,h.current.2.1⟩⟩

theorem PhysicalEntry.queue (h : PhysicalEntry QueueVisits w e sig b k i) :
    QueueCut e sig b k (traceWith e sig b k) :=
  h.prior.2.2 (.inl h.src.user.cpu.ready.slot.user.cpl)

theorem queueStart
    (admin : ∀ {w e sig b}, Booted pin w e b → TxAdminPath w e sig b) :
    PhysicalStart QueueVisits where
  initial hb first :=
    ⟨serviceStart.initial hb first,fun _ => firstQueueOfAdmin hb (admin hb) first⟩
  user := by
    intro w e sig b k v p src tr log h
    refine ⟨serviceStart.user p src tr log h.1,fun _ => ?_⟩
    obtain ⟨t,ret,eq⟩ := tr.retirement
    have next := congrArg Prod.fst eq
    change traceWith e sig b (k+1) =
      (complete e (raiseSignal (sig k) (traceWith e sig b k)) t).1 at next
    rw [next]
    exact (h.2 (.inl src.user.cpu.ready.slot.user.cpl)).retire p.boot
      src.user.system.device.scheduled ret
  iret := by
    intro w e sig b k v p src irq h
    refine ⟨serviceStart.iret p src irq h.1,fun _ => ?_⟩
    have mid := h.2 (.inr ⟨k,rfl,src.user.cpu.ready.slot.user.cpl⟩)
    have leave := UserRun.UserEdge.leave (b := b) irq
    have path : Span e sig (RunService.QuietCpu e sig) (k+1) (traceWith e sig b (k+1))
        (k+2) (traceWith e sig b (k+2)) :=
      .snoc (.zero _ _) irq.trip.leave ⟨irq.landing.1,irq.trip.restore.quiet.2.2,
        .noStores irq.leaveReplays irq.trip.restore.stores,
        (RunNmi.registerSteps irq.trip irq.enterReplays irq.leaveReplays).2⟩
    apply mid.quiet p.boot path (fun step => step)
    · apply leave.frame.mono
      intro q hq
      left
      have := hq.range
      change 0x200000 ≤ q.toNat ∧ q.toNat < 0x1200000
      omega
    · apply leave.frame.mono
      intro q hq
      left
      change 0x200000 ≤ q.toNat ∧ q.toNat < 0x1200000
      unfold EgressRun.TxIndices Window at hq
      omega

theorem PhysicalPlan.queues (h : PhysicalPlan ServiceVisits w e sig b V k x)
    (act : traceWith e sig b k = x) (cov : CoveredPrefix e sig b k)
    (finish : ∀ {l y}, V l y → QueueCut e sig b l y) :
    PhysicalPlan QueueVisits w e sig b V k x := by
  obtain ⟨n,pos,path⟩ := h
  let T : Check := fun j a c o =>
    PhysicalTick ServiceVisits w e sig b j a c o ∧ traceWith e sig b j = a
  have logged := path.onTrace (H := fun _ _ => True) (Q := T) act cov trivial
    (fun _ step atK _ _ => ⟨⟨step,atK⟩,trivial⟩)
  refine ⟨n,pos,(logged.mapTarget (Q := PhysicalTick QueueVisits w e sig b) ?_).weaken
    (fun out => out.1)⟩
  rintro j a c o _ ⟨tick,actual⟩ target
  refine ⟨tick.priv,tick.transport,tick.clock,tick.pid,?_⟩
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

end Kernel.Proofs.Direct.NetRun.DenialVisit
