import Kernel.Proofs.NicBarDisabled

namespace Kernel.Proofs.Direct.NicBar
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Guarantees
open Kernel.Spec.Platform Kernel.Proofs.Checked.Execution
set_option autoImplicit false
set_option maxHeartbeats 300000

structure DisabledAt (s : TraceStates) (obs : TraceEvents) (d k : Nat) : Prop where
  lt : d < k
  was : (s d).nic.dev.ctrl.disabled = false
  now : Draining (s k)
  since : ∀ t, d < t → t ≤ k →
    (s t).nic.dev.ctrl.disabled = true ∧ (s t).nic.dev.ctrl.groups = 0
  kept : ∀ t, d < t → t < k → Console.QueueEdge (s t) (s (t+1)) (obs t)

variable {s : TraceStates} {obs : TraceEvents} {d i j k : Nat}
  {e : PlatformEnv} {sig : SignalSchedule} {b x y : PlatformState} {o : StepObs}

theorem DisabledAt.start (d : Nat) (was : (s d).nic.dev.ctrl.disabled = false)
    (start : Draining (s (d+1))) : DisabledAt s obs d (d+1) := by
  refine ⟨Nat.lt_succ_self _,was,start,?_,?_⟩
  · intro t lo hi
    rw [show t = d+1 by omega]
    exact ⟨start.off,start.groups⟩
  · intro t lo hi
    omega

theorem DisabledAt.next (h : DisabledAt s obs d k) (step : DrainStep (s k) (s (k+1)) (obs k)) :
    DisabledAt s obs d (k+1) := by
  refine ⟨Nat.lt_succ_of_lt h.lt,h.was,step.after,?_,?_⟩
  · intro t lo hi
    rcases Nat.lt_or_eq_of_le hi with prev|rfl
    · exact h.since t lo (Nat.le_of_lt_succ prev)
    · exact ⟨step.after.off,step.after.groups⟩
  · intro t lo hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with prev|rfl
    · exact h.kept t lo prev
    · exact step.queue

theorem DisabledAt.pending (h : DisabledAt s obs d k) : Console.PendingHistory s obs k := by
  refine ⟨h.now.budget,?_⟩
  intro a hi was since
  have dk := h.lt
  have same : a = d := by
    rcases Nat.lt_trichotomy a d with before|eq|after
    · have on := since d before (Nat.le_of_lt dk)
      rw [h.was] at on
      contradiction
    · exact eq
    · have on := (h.since a after (by omega)).1
      rw [was] at on
      contradiction
  subst a
  exact h.kept

theorem DisabledAt.advance (h : DisabledAt (traceWith e sig b) (obsWith e sig b) d k)
    (edge : Edge e sig k x y o) (control : ControlEdge k x y o)
    (actual : traceWith e sig b k = x) (cov : CoveredPrefix e sig b k) :
    CoveredPrefix e sig b (k+1) ∧ traceWith e sig b (k+1) = y ∧
    DisabledAt (traceWith e sig b) (obsWith e sig b) d (k+1) := by
  obtain ⟨cov',after,log⟩ := edge.actual actual cov
  obtain ⟨_,_,step⟩ := control
  subst x
  exact ⟨cov',after,h.next (by rw [after,log]; exact step.drain h.now)⟩

theorem DisabledAt.through (h : DisabledAt (traceWith e sig b) (obsWith e sig b) d i)
    (path : Span e sig ControlEdge i x j y)
    (actual : traceWith e sig b i = x) (cov : CoveredPrefix e sig b i) :
    DisabledAt (traceWith e sig b) (obsWith e sig b) d j := by
  have run := path.fold (fun k z => CoveredPrefix e sig b k ∧ traceWith e sig b k = z ∧
    DisabledAt (traceWith e sig b) (obsWith e sig b) d k) ⟨cov,actual,h⟩ (by
      rintro k a c r ⟨covered,atK,pre⟩ edge step
      exact pre.advance edge step atK covered)
  exact run.2.2

end Kernel.Proofs.Direct.NicBar
