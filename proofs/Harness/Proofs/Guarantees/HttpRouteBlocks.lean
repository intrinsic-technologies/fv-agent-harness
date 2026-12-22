import Harness.Proofs.Guarantees.AuthorizeJournal
import Harness.Proofs.Guarantees.HttpRouteRead

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 600000
set_option backward.isDefEq.lazyWhnfCore true
namespace Harness.Proofs.ServiceObservable.HttpRoute

open Harness.Spec.Headline
open JobChannel (Bytes)
open JobChannel.HTTPS.Agent

attribute [local irreducible] Harness.Spec.Runtime.Run.state

variable {r : KernelRun} {i j k n m : Nat} {bs : List Bytes}
    {x : TlsExchange} {earlier : List TlsExchange}

theorem ReadSpan.order (span : ReadSpan r i j bs) : i ≤ j := by
  induction span with
  | quiet le => exact le
  | failed | positive => exact Nat.le_succ _
  | join _ _ first last => exact Nat.le_trans first last

theorem ReadSpan.update (span : ReadSpan r i j bs) (start : k ≤ i)
    (old : tlsAttempts r k (i-k) = earlier ++ [x]) :
    tlsAttempts r k (j-k) = earlier ++ [{x with reads := bs.reverse ++ x.reads}] := by
  induction span generalizing x with
  | @quiet i j le silent =>
    have q : JournalQuiet r (k+(i-k)) (k+(j-k)) := by
      rw [Nat.add_sub_of_le start, Nat.add_sub_of_le (Nat.le_trans start le)]
      exact silent
    rw [q.same (by omega)]
    exact old
  | @failed i entry bad =>
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le start
    rw [show k+n+1-k = n+1 by omega, journalReadFailed entry bad]
    rw [Nat.add_sub_cancel_left] at old
    exact old
  | @positive i entry ok =>
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le start
    rw [Nat.add_sub_cancel_left] at old
    rw [show k+n+1-k = n+1 by omega]
    exact journalRead old entry ok
  | join a _ first last =>
    have result := last (Nat.le_trans start a.order) (first start old)
    simpa only [List.reverse_append,List.append_assoc] using result

theorem ReadSpan.recorded (span : ReadSpan r (k+n) (k+m) bs)
    (old : tlsAttempts r k n = earlier ++ [x]) :
    tlsAttempts r k m = earlier ++ [{x with reads := bs.reverse ++ x.reads}] := by
  have h := span.update (k := k) (x := x) (earlier := earlier) (Nat.le_add_right _ _)
  rw [Nat.add_sub_cancel_left,Nat.add_sub_cancel_left] at h
  exact h old

private theorem observeLength (r : KernelRun) (i : Nat) (xs : List TlsExchange) :
    xs.length ≤ (observeTls r i xs).length := by
  simp only [observeTls]
  split
  · simp
  split
  · rw [List.length_cons,List.length_drop]
    omega
  split
  · split
    all_goals first | exact Nat.le_refl _ | (rw [List.length_cons,List.length_drop]; omega)
  split
  · rw [List.length_cons,List.length_drop]
    omega
  · exact Nat.le_refl _

theorem lengthMono (r : KernelRun) (k : Nat) (le : n ≤ m) :
    (tlsAttempts r k n).length ≤ (tlsAttempts r k m).length := by
  induction le with
  | refl => exact Nat.le_refl _
  | @step i _ ih =>
    rw [journalStep,List.length_reverse]
    apply Nat.le_trans ih
    simpa only [List.length_reverse] using
      observeLength r (k+i) (tlsAttempts r k i).reverse

theorem noSecondPost {y : TlsExchange}
    (start : tlsAttempts r k n = earlier ++ [x])
    (stop : tlsAttempts r k m = earlier ++ [y]) :
    ∀ i, k+n ≤ i → i < k+m → serviceArrival r i ServiceSite.post = false := by
  intro i lo hi
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show k ≤ i by omega)
  apply Bool.eq_false_iff.mpr
  intro entry
  have prev := lengthMono r k (show n ≤ j by omega)
  have next := lengthMono r k (show j+1 ≤ m by omega)
  simp only [start,List.length_append,List.length_singleton] at prev
  simp only [journalPost entry,stop,List.length_append,List.length_singleton] at next
  omega

end Harness.Proofs.ServiceObservable.HttpRoute
