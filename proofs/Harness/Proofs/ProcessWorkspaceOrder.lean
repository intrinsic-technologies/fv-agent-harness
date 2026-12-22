import Harness.Proofs.ProcessWorkspaceSpec
import Harness.Proofs.ProcessToolsFrames

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

namespace Harness.Proofs.ProcessWorkspace
open Harness.Spec.Headline Harness.Spec.Headline.ToolIO
open Harness.Proofs.ProcessToolFiles
open JobChannel.HTTPS.Agent JobChannel.Harness
open Workspace (Request)

variable {r : KernelRun} {k n d : Nat}

noncomputable def remaining (r : KernelRun) (k n d : Nat) : List Row :=
  (fileCalls r k n).filter fun x => decide (d ≤ rank r k x)

theorem remaining_zero : remaining r k n 0 = fileCalls r k n := by
  simp [remaining]

theorem remaining_nil (past : (frames r k n).length < d) : remaining r k n d = [] := by
  refine List.filter_eq_nil_iff.mpr ?_
  rintro ⟨j,p⟩ mem
  have upper := (mem_fileCalls.mp mem).2.1
  have le := (ProcessTools.frames_mono r k (show j-k ≤ n by omega)).length_le
  intro hit
  change decide (d ≤ (frames r k (j-k)).length) = true at hit
  exact Nat.not_le_of_lt (Nat.lt_of_le_of_lt le past) (of_decide_eq_true hit)

private theorem one_more : fileCalls r k (n+1) = fileCalls r k n ∨
    ∃ p, fileCalls r k (n+1) = fileCalls r k n ++ [(k+n,p)] := by
  have step (f : Nat → Option Row) (time : ∀ x, f n = some x → x.1 = k+n) :
      (List.range (n+1)).filterMap f = (List.range n).filterMap f ∨
      ∃ p : Fin 16, (List.range (n+1)).filterMap f = (List.range n).filterMap f ++ [(k+n,p)] := by
    rw [List.range_succ,List.filterMap_append]
    cases last : f n with
    | none => exact .inl (by rw [List.filterMap_cons_none last,List.filterMap_nil,List.append_nil])
    | some x =>
      refine .inr ⟨x.2,?_⟩
      rw [List.filterMap_cons_some last,List.filterMap_nil,← time x last]
  unfold fileCalls
  apply step
  intro x hit
  obtain ⟨p,_,someCall⟩ := Option.bind_eq_some_iff.mp hit
  split at someCall
  · obtain rfl := Option.some.inj someCall
    rfl
  · contradiction

theorem ordered_rows : (rows r k n d).Pairwise (fun x y => x.1 < y.1) := by
  unfold rows
  apply List.Pairwise.filter
  induction n with
  | zero => simp [fileCalls]
  | succ n ih =>
    rcases one_more (r := r) (k := k) (n := n) with same | ⟨p,step⟩
    · rw [same]
      exact ih
    rw [step]
    refine List.pairwise_append.mpr ⟨ih,by simp,?_⟩
    rintro ⟨j,q⟩ mem y last
    obtain rfl := List.mem_singleton.mp last
    exact (mem_fileCalls.mp mem).2.1

theorem remaining_split : remaining r k n d = rows r k n d ++ remaining r k n (d+1) := by
  induction n with
  | zero => simp [remaining,rows,fileCalls]
  | succ n ih =>
    rcases one_more (r := r) (k := k) (n := n) with same | ⟨p,step⟩
    · unfold remaining rows at *
      rw [same]
      exact ih
    let x : Row := (k+n,p)
    have eq (f : Row → Bool) : (fileCalls r k (n+1)).filter f =
        (fileCalls r k n).filter f ++ (if f x then [x] else []) := by
      rw [step,List.filter_append,List.filter_cons,List.filter_nil]
    unfold remaining rows
    rw [eq,eq,eq]
    unfold remaining rows at ih
    rw [ih]
    rcases Nat.lt_trichotomy (rank r k x) d with lt | hit | gt
    · simp [Nat.not_le_of_lt lt, Nat.ne_of_lt lt,
        show ¬ d+1 ≤ rank r k x by omega]
    · have len : (frames r k n).length < d+1 := by
        simp only [x,rank,Nat.add_sub_cancel_left] at hit
        omega
      have last := remaining_nil (r := r) (k := k) (n := n) len
      unfold remaining at last
      rw [last]
      simp [hit]
    · simp [Nat.le_of_lt gt,Nat.ne_of_gt gt,show d+1 ≤ rank r k x from gt,
        List.append_assoc]

variable {xs ys : List Row} {qs tail : List Request} {full : Prop}

theorem Matches.weaken (h : Matches r k n full xs qs) : Matches r k n False xs qs := by
  induction h with
  | nil => exact .nil False.elim
  | cons row _ ih => exact .cons row ih

theorem Matches.append (h : Matches r k n full xs qs) (done : full)
    (next : Matches r k n False ys tail) :
    Matches r k n False (xs ++ ys) (qs ++ tail) := by
  induction h with
  | nil endAt => rw [endAt done]; exact next
  | cons row _ ih => exact .cons row ih

theorem Matches.lookup (h : Matches r k n full xs qs) {idx : Nat} {x : Row}
    (hit : xs[idx]? = some x) :
    ∃ q, qs[idx]? = some q ∧ Receipt r k n x q := by
  induction h generalizing idx with
  | nil => simp at hit
  | cons row _ ih =>
    cases idx with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at hit
      subst x
      exact ⟨_,rfl,row⟩
    | succ i => exact ih (idx := i) hit

end Harness.Proofs.ProcessWorkspace
