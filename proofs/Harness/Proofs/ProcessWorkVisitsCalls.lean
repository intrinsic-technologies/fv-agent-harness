import Harness.Proofs.ProcessWorkVisitsWalk
import Harness.Proofs.ProcessWorkVisitsResume

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 16384
set_option backward.isDefEq.lazyWhnfCore true

namespace Harness.Proofs.ProcessWorkspace.Visits
open Harness.Spec.Runtime Harness.Spec.Headline
open JobChannel.HTTPS.Agent JobChannel.Harness
open Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.ProcessView (Call Away Next)
open JobChannel.HTTPS.Agent.ToolsShared (CPU)
open ProcessResults (Request Resume)

variable {r : KernelRun} {k n i j l pc : Nat} {f : Frame} {a : Tools.Action}
  {s t : CPU} {es : List ResultIO.Event}

theorem Here.pending (h : Here r k n i f a es j s) (w : Walk r k n i)
    (lt : j < k+n) (call : Call large r.state 1 j)
    (file : ToolIO.FileNumber (r.state j) 1) (away : Away r.state 1 j (k+n)) :
    Stopped r k n i (eventRows es ++ [(j,1)]) := by
  obtain ⟨_,owns⟩ := w.ownership
  have same := ProcessTools.taken_same owns h.active.user away h.bound (Nat.le_refl _)
    (fun _ => file_not_read file)
  have len := (ProcessTools.current_later h.past.current same).1
  have cut := ParentOnly.away w.parent h.past.lo lt (Nat.le_refl _) away
  rw [Nat.add_sub_cancel_left] at cut len
  constructor
  · rw [cut,rows_issue h.past.lo h.past.current call file,h.exactRows]
  · exact Nat.not_lt.mpr (Nat.le_of_eq len)

theorem Here.resumed (h : Here r k n i f a es j s) (w : Walk r k n i)
    (call : Call large r.state 1 j) (file : ToolIO.FileNumber (r.state j) 1)
    (hi : l ≤ k+n) (edge : Next r.state 1 j l) (now : ProcessTools.Active r l 1 t) :
    Here r k n i f a (es ++ [⟨j,l⟩]) l t := by
  obtain ⟨_,owns⟩ := w.ownership
  have le := Nat.le_of_lt edge.order
  have same := ProcessTools.taken_same owns edge.start edge.away le hi
    (fun _ => file_not_read file)
  refine ⟨h.past.call edge same call,ProcessTools.accepted_later h.accepted le same,hi,now,?_⟩
  rw [ParentOnly.away w.parent h.past.lo edge.order hi edge.away,
    rows_issue h.past.lo h.past.current call file,h.exactRows]
  simp only [eventRows,List.map_append,List.map_cons,List.map_nil]

theorem Here.resume (h : Here r k n i f a es j s) (w : Walk r k n i)
    (pv : ToolsView r k n)
    (req : Request s pc)
    (file : ∀ u, j ≤ u → u < k+n → Here r k n i f a es u s → Call large r.state 1 u →
      ToolIO.FileNumber (r.state u) 1) :
    Stopped r k n i (eventRows es) ∨
    ∃ u, j ≤ u ∧ u < k+n ∧ Here r k n i f a es u s ∧ Call large r.state 1 u ∧
      (Stopped r k n i (eventRows es ++ [(u,1)]) ∨
        ∃ l t, Resume r k n ⟨u,l⟩ s t pc ∧ Here r k n i f a (es ++ [⟨u,l⟩]) l t) := by
  suffices all : ∀ d b, j ≤ b → k+n-b = d → Here r k n i f a es b s →
      Stopped r k n i (eventRows es) ∨
      ∃ u, j ≤ u ∧ u < k+n ∧ Here r k n i f a es u s ∧ Call large r.state 1 u ∧
        (Stopped r k n i (eventRows es ++ [(u,1)]) ∨
          ∃ l t, Resume r k n ⟨u,l⟩ s t pc ∧ Here r k n i f a (es ++ [⟨u,l⟩]) l t) from
    all _ _ (Nat.le_refl _) rfl h
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro u lo left atU
    rcases Nat.eq_or_lt_of_le atU.bound with last | before
    · exact .inl (atU.atEnd last)
    rcases issue w.kernel w.cov pv atU.past.lo before atU.active req with ⟨miss,again⟩ | start
    · rcases w.later atU.active.user with away | ⟨v,hi,edge⟩
      · exact .inl (atU.stop w miss away)
      have lt := edge.order
      exact ih (k+n-v) (by omega) v (by omega) rfl (atU.quiet w miss hi edge (again v hi edge))
    have number := file u lo before atU start.call
    refine .inr ⟨u,lo,before,atU,start.call,?_⟩
    rcases w.later atU.active.user with away | ⟨v,hi,edge⟩
    · exact .inl (atU.pending w before start.call number away)
    obtain ⟨res,active⟩ :=
      returned w.kernel w.cov pv atU.past.lo hi atU.active.toSample req start edge
    exact .inr ⟨v,_,res,atU.resumed w start.call number hi edge active⟩

end Harness.Proofs.ProcessWorkspace.Visits
