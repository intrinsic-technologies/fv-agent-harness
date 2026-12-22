import Harness.Proofs.ProcessWorkVisitsRows
import Harness.Proofs.ProcessToolsOrdinary

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 16384
set_option backward.isDefEq.lazyWhnfCore true

namespace Harness.Proofs.ProcessWorkspace.Visits
open Harness.Spec.Runtime Harness.Spec.Headline
open JobChannel.HTTPS.Agent JobChannel.Harness
open Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.ProcessView (User Call Away Next)
open Kernel.Spec.Execution
open JobChannel.HTTPS.Agent.ToolsShared (CPU)
open JobChannel.Startup
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {r : KernelRun} {k n i j l : Nat} {f : Frame} {a : Tools.Action}
  {s t : CPU} {es : List ResultIO.Event}

structure Walk (r : KernelRun) (k n i : Nat) : Prop where
  kernel : Kernel
  cov : r.Covered (k+n)
  parent : ParentOnly r k n i
  ownership : ∃ who, ProcessTools.CommandIssues r k n who
  follows : ProcessTools.Follows r k n 1

structure Here (r : KernelRun) (k n i : Nat) (f : Frame) (a : Tools.Action)
    (es : List ResultIO.Event) (j : Nat) (s : CPU) : Prop where
  past : ProcessResults.Past r k j i f es
  accepted : ToolIO.Accepted r k j i f a
  bound : j ≤ k+n
  active : ProcessTools.Active r j 1 s
  exactRows : rows r k (j-k) (i+1) = eventRows es

theorem Walk.later (w : Walk r k n i) (start : User r.state j 1) :
    Away r.state 1 j (k+n) ∨ ∃ l, l ≤ k+n ∧ Next r.state 1 j l := by
  by_cases gap : Away r.state 1 j (k+n)
  · exact .inl gap
  have seen : ∃ l, j < l ∧ l < k+n ∧ User r.state l 1 := by
    apply Classical.byContradiction
    intro no
    exact gap (fun l lo hi user => no ⟨l,lo,hi,user⟩)
  obtain ⟨l,lt,hi,stop⟩ := seen
  right
  induction l using Nat.strongRecOn with
  | ind l ih =>
    by_cases prior : ∃ b, j < b ∧ b < l ∧ User r.state b 1
    · obtain ⟨b,lo,before,visit⟩ := prior
      exact ih b before lo (by omega) visit
    exact ⟨l,by omega,start,lt,fun b lo before visit => prior ⟨b,lo,before,visit⟩,stop,
      (ProcessTools.tools_pid w.kernel (w.cov.mono (by omega)) stop).trans
        (ProcessTools.tools_pid w.kernel (w.cov.mono (by omega)) start).symm⟩

theorem Here.atEnd (h : Here r k n i f a es j s) (eq : j = k+n) :
    Stopped r k n i (eventRows es) := by
  have cut := h.exactRows
  have len := h.past.current.1
  rw [eq,Nat.add_sub_cancel_left] at cut len
  exact ⟨cut,Nat.not_lt.mpr (Nat.le_of_eq len)⟩

theorem Here.quiet (h : Here r k n i f a es j s) (w : Walk r k n i)
    (miss : ¬ Call large r.state 1 j) (hi : l ≤ k+n) (edge : Next r.state 1 j l)
    (now : ProcessTools.Active r l 1 t) : Here r k n i f a es l t := by
  obtain ⟨_,owns⟩ := w.ownership
  have le := Nat.le_of_lt edge.order
  have same := ProcessTools.taken_same owns edge.start edge.away le hi (fun call _ _ => miss call)
  exact ⟨h.past.quiet edge same miss,ProcessTools.accepted_later h.accepted le same,hi,now,
    (ParentOnly.quiet w.parent h.past.lo le hi edge.away miss).trans h.exactRows⟩

theorem Here.stop (h : Here r k n i f a es j s) (w : Walk r k n i)
    (miss : ¬ Call large r.state 1 j) (away : Away r.state 1 j (k+n)) :
    Stopped r k n i (eventRows es) := by
  obtain ⟨_,owns⟩ := w.ownership
  have same := ProcessTools.taken_same owns h.active.user away h.bound (Nat.le_refl _)
    (fun call _ _ => miss call)
  have len := (ProcessTools.current_later h.past.current same).1
  have cut := (ParentOnly.quiet w.parent h.past.lo h.bound (Nat.le_refl _) away miss).trans
    h.exactRows
  rw [Nat.add_sub_cancel_left] at cut len
  exact ⟨cut,Nat.not_lt.mpr (Nat.le_of_eq len)⟩

theorem Here.step (h : Here r k n i f a es j s) (w : Walk r k n i)
    (go : ToolsTrace.Step s t) :
    Stopped r k n i (eventRows es) ∨ ∃ l, j ≤ l ∧ Here r k n i f a es l t := by
  suffices all : ∀ d j, k+n-j = d → Here r k n i f a es j s →
      Stopped r k n i (eventRows es) ∨ ∃ l, j ≤ l ∧ Here r k n i f a es l t from
    all _ _ rfl h
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro u left atU
    rcases Nat.eq_or_lt_of_le atU.bound with last | before
    · exact .inl (atU.atEnd last)
    obtain ⟨miss,move⟩ := w.follows u atU.past.lo before s t atU.active go
    rcases w.later atU.active.user with away | ⟨v,hi,edge⟩
    · exact .inl (atU.stop w miss away)
    have lt := edge.order
    rcases move v hi edge with retry | done
    · rcases ih (k+n-v) (by omega) v rfl (atU.quiet w miss hi edge retry) with
        stop | ⟨l,le,there⟩
      · exact .inl stop
      · exact .inr ⟨l,by omega,there⟩
    exact .inr ⟨v,Nat.le_of_lt lt,atU.quiet w miss hi edge done⟩

theorem Here.route (h : Here r k n i f a es j s) (w : Walk r k n i)
    (path : ProcessResults.Route s t) :
    Stopped r k n i (eventRows es) ∨ ∃ l, j ≤ l ∧ Here r k n i f a es l t := by
  induction path generalizing j with
  | nil => exact .inr ⟨j,Nat.le_refl _,h⟩
  | cons go _ ih =>
    rcases h.step w go with stop | ⟨b,lo,atB⟩
    · exact .inl stop
    rcases ih atB with stop | ⟨l,le,there⟩
    · exact .inl stop
    exact .inr ⟨l,Nat.le_trans lo le,there⟩

end Harness.Proofs.ProcessWorkspace.Visits
