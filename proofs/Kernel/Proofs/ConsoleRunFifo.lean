import Kernel.Proofs.DmaRunFifo
import Kernel.Spec.Guarantees.NicStatus

namespace Kernel.Proofs.Direct.Console
open Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxHeartbeats 650000

structure QueueEdge (x y : PlatformState) (o : StepObs) : Prop where
  suffix : DmaRun.EventSuffix x.nic.dev y.nic.dev
  journal : Dma.aenqWrites o.deviceJournal = [] ∨
    (Dma.aenqWrites o.deviceJournal).map (fun w => w.addr.toNat) =
      Dma.aenqAddresses x.nic.dev.ctrl.produced

structure LinkStep (x y : PlatformState) (o : StepObs) : Prop extends QueueEdge x y o where
  credits : y.nic.dev.ctrl.credits = x.nic.dev.ctrl.credits
  steady : y.nic.dev.ctrl.produced = x.nic.dev.ctrl.produced →
    y.nic.dev.ctrl.link = x.nic.dev.ctrl.link

structure PendingHistory (s : TraceStates) (obs : TraceEvents) (k : Nat) : Prop where
  budget : DmaRun.EventBudget (s k).nic.dev
  since : ∀ d, d < k → (s d).nic.dev.ctrl.disabled = false →
    (∀ j, d < j → j ≤ k → (s j).nic.dev.ctrl.disabled = true) →
    ∀ t, d < t → t < k → QueueEdge (s t) (s (t+1)) (obs t)

variable {x y : PlatformState} {o : StepObs} {i : Ena.Input}
  {s : TraceStates} {obs : TraceEvents} {k d sample : Nat}

theorem LinkStep.ofEvent
    (step : DmaRun.EventStep x.nic.dev y.nic.dev i o.deviceJournal) : LinkStep x y o := by
  refine ⟨⟨step.suffix,?_⟩,step.credits,?_⟩
  · rcases step.result with ⟨_,_,_,no⟩|⟨_,_,_,_,_,_,_,log,_⟩
    · exact .inl no
    · exact .inr log
  · intro same
    rcases step.result with ⟨_,_,link,_⟩|⟨_,_,_,_,_,_,inc,_⟩
    · exact link
    · omega

theorem PendingHistory.succ (history : PendingHistory s obs k)
    (_disabled : (s k).nic.dev.ctrl.disabled = true)
    (step : LinkStep (s k) (s (k+1)) (obs k)) :
    PendingHistory s obs (k+1) := by
  refine ⟨step.suffix.budget history.budget step.credits,?_⟩
  intro a ak was since t lo hi
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt|rfl
  · exact history.since a (by omega) was (fun j hj le => since j hj (by omega)) t lo lt
  · exact step.toQueueEdge

theorem queueSegment {j : Nat} (lo : sample ≤ j)
    (edges : ∀ t, sample ≤ t → t < j → QueueEdge (s t) (s (t+1)) (obs t)) :
    DmaRun.EventSuffix (s sample).nic.dev (s j).nic.dev := by
  induction j with
  | zero =>
    rw [show sample = 0 by omega]
    exact .refl _
  | succ j ih =>
    rcases Nat.lt_or_eq_of_le lo with lt|rfl
    · have pre := ih (by omega) (fun t a b => edges t a (by omega))
      exact pre.trans (edges j (by omega) (Nat.lt_succ_self _)).suffix
    · exact .refl _

def LinkResult (s : TraceStates) (obs : TraceEvents) (d sample k : Nat) : Prop :=
  ((s k).nic.dev.ctrl.produced = (s sample).nic.dev.ctrl.produced ∧
    (s k).nic.dev.ctrl.credits = (s k).nic.dev.ctrl.produced + 16 ∧
    (s k).nic.dev.ctrl.link = true) ∨
  (∃ pre sent,
    (s sample).nic.dev.ctrl.produced < (s k).nic.dev.ctrl.produced ∧
    (s (d+1)).nic.dev.ctrl.pendingEvents = pre ++ (s sample).nic.dev.ctrl.pendingEvents ∧
    (s sample).nic.dev.ctrl.pendingEvents = sent ++ (s k).nic.dev.ctrl.pendingEvents ∧
    sent.length = (s k).nic.dev.ctrl.produced - (s sample).nic.dev.ctrl.produced ∧
    (s k).nic.dev.ctrl.produced + (s k).nic.dev.ctrl.pendingEvents.length ≤
      (s k).nic.dev.ctrl.credits ∧
    (s k).nic.dev.ctrl.credits = (s sample).nic.dev.ctrl.credits ∧
    ∀ t, sample ≤ t → t < k →
      Dma.aenqWrites (obs t).deviceJournal = [] ∨
      (Dma.aenqWrites (obs t).deviceJournal).map (fun w => w.addr.toNat) =
        Dma.aenqAddresses (s t).nic.dev.ctrl.produced)

theorem LinkResult.next (h : LinkResult s obs d sample k)
    (history : PendingHistory s obs k)
    (ds : d < sample) (sk : sample ≤ k) (was : (s d).nic.dev.ctrl.disabled = false)
    (since : ∀ t, d < t → t ≤ k → (s t).nic.dev.ctrl.disabled = true)
    (paid : (s sample).nic.dev.ctrl.credits = (s sample).nic.dev.ctrl.produced + 16)
    (step : LinkStep (s k) (s (k+1)) (obs k)) : LinkResult s obs d sample (k+1) := by
  have edges := history.since d (by omega) was since
  obtain ⟨pre,before,_⟩ := queueSegment (sample := d+1) (j := sample) ds
    (fun t lo hi => edges t lo (by omega))
  have first := queueSegment sk (fun t lo hi => edges t (by omega) hi)
  obtain ⟨sent,after,count⟩ := first.trans step.suffix
  have credits := step.credits
  obtain ⟨_,_,old⟩ := first
  obtain ⟨_,_,inc⟩ := step.suffix
  by_cases same : (s (k+1)).nic.dev.ctrl.produced = (s sample).nic.dev.ctrl.produced
  · rcases h with ⟨_,room,link⟩|⟨_,_,lt,_⟩
    · exact .inl ⟨same,by omega,(step.steady (by omega)).trans link⟩
    · omega
  · refine .inr ⟨pre,sent,by omega,before,after,by omega,
      (step.suffix.budget history.budget credits).1,?_,?_⟩
    · rcases h with ⟨eq,room,_⟩|⟨_,_,_,_,_,_,_,fixed,_⟩ <;> omega
    · intro t lo hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt|rfl
      · exact (edges t (by omega) lt).journal
      · exact step.journal

theorem observed_succ (history : PendingHistory s obs k)
    (h : ObservedLinkUp s obs k)
    (disabled : (s (k+1)).nic.dev.ctrl.disabled = true)
    (groups : (s (k+1)).nic.dev.ctrl.groups = 0)
    (step : LinkStep (s k) (s (k+1)) (obs k)) :
    ObservedLinkUp s obs (k+1) := by
  obtain ⟨a,u,c,t,r,b,p,ds,uc,ct,tr,rb,bp,pk,was,on',zero,since,
    up,ring,ack,db,link,ok,room,load,cpl,pc,next,first,flag,tail⟩ := h
  refine ⟨a,u,c,t,r,b,p,ds,uc,ct,tr,rb,bp,Nat.lt_succ_of_lt pk,was,on',zero,?_,
    up,ring,ack,db,link,ok,room,load,cpl,pc,next,first,flag,?_⟩
  · intro j dj jk
    rcases Nat.lt_or_eq_of_le jk with lt|rfl
    · exact since j dj (Nat.le_of_lt_succ lt)
    · exact ⟨disabled,groups⟩
  · exact LinkResult.next tail history ds (by omega) was (fun j lo hi => (since j lo hi).1)
      room step

end Kernel.Proofs.Direct.Console
