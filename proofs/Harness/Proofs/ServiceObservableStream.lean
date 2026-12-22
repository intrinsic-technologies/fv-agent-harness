import Harness.Spec.Service.Observable
import Harness.Proofs.FamilyChoice

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 250000
set_option maxRecDepth 2048

namespace Harness.Proofs.ServiceObservable

open Harness.Spec.Headline Harness.Spec.ServiceSlot Harness.Spec.ServiceSecurity
open JobChannel (Bytes)
open JobChannel.HTTPS.Agent JobChannel.HTTPS.Agent.ServiceElf

variable {r : KernelRun} {k : Nat} {key : Bytes}

def writes (xs : List TlsExchange) : List TlsWrite :=
  xs.flatMap fun x => x.writes.reverse

theorem accepted_eq (xs : List TlsExchange) :
    (writes xs).flatMap TlsWrite.accepted = xs.flatMap TlsExchange.sent := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [writes,List.flatMap_cons,List.flatMap_append,List.flatMap_cons]
    exact congrArg (x.sent ++ ·) ih

def message (key : Bytes) (x : TlsExchange) : Bytes :=
  Http.header key x.body.length ++ x.body

private theorem arguments_fit (h b : Bytes) (i : Nat) :
    (if i < h.length then h.drop i else b.drop (i - h.length)).take 16384 <+:
      (h ++ b).drop i := by
  by_cases lt : i < h.length
  · rw [ite_eq_left lt,List.drop_append_of_le_length (Nat.le_of_lt lt)]
    exact (List.take_prefix _ _).trans (List.prefix_append _ _)
  · have drop : (h ++ b).drop i = b.drop (i - h.length) := by
      conv => lhs; arg 1; rw [← Nat.add_sub_of_le (Nat.le_of_not_gt lt)]
      rw [← List.drop_drop,List.drop_left]
    rw [ite_eq_right lt,drop]
    exact List.take_prefix _ _

def fits (ws : List TlsWrite) (stream : Bytes) : Prop :=
  ∀ before w after, ws = before ++ w :: after →
    w.bytes <+: stream.drop (before.flatMap TlsWrite.accepted).length

private theorem one_fits {x : TlsExchange} (auth : x.Authorized r key) :
    fits x.writes.reverse (message key x) := by
  intro before w after splitAt
  have buf := (auth.2.2.2 before w after splitAt).1
  rw [buf]
  exact arguments_fit _ _ _

private theorem split_writes {left right past ahead : List TlsWrite} {w : TlsWrite}
    (eq : left ++ right = past ++ w :: ahead) :
    (∃ tail, left = past ++ w :: tail) ∨
    (∃ middle, past = left ++ middle ∧ right = middle ++ w :: ahead) := by
  rcases List.append_eq_append_iff.mp eq with ⟨start,before,after⟩ | ⟨tail,before,after⟩
  · exact Or.inr ⟨start,before,after⟩
  cases tail with
  | nil =>
    rw [List.append_nil] at before
    exact Or.inr ⟨[],by rw [before,List.append_nil],after.symm⟩
  | cons f tail =>
    obtain ⟨rfl,_⟩ := List.cons.inj after
    exact Or.inl ⟨tail,before⟩

private theorem concat_fits {ws vs : List TlsWrite} {a b : Bytes}
    (left : fits ws a) (right : fits vs b) (complete : ws.flatMap TlsWrite.accepted = a) :
    fits (ws ++ vs) (a ++ b) := by
  intro before w after splitAt
  rcases split_writes splitAt with ⟨tail,h⟩ | ⟨prior,rfl,h⟩
  · have len : (before.flatMap TlsWrite.accepted).length ≤ a.length := by
      rw [← complete,h,List.flatMap_append,List.length_append]
      exact Nat.le_add_right _ _
    rw [List.drop_append_of_le_length len]
    exact (left _ _ _ h).trans (List.prefix_append _ _)
  · rw [List.flatMap_append,complete,List.length_append,← List.drop_drop,List.drop_left]
    exact right prior w after h

private theorem empty_retained :
    ProviderHistory.retained (Http.response [].reverse) = none := by rfl

theorem posts_stream {h : History.State} {used : Bytes} {xs : List TlsExchange}
    (auth : authorizedPosts r k key h used xs) :
    (xs.flatMap TlsExchange.sent <+: xs.flatMap (message key)) ∧
    fits (writes xs) (xs.flatMap (message key)) := by
  induction xs generalizing h used with
  | nil =>
    refine ⟨List.prefix_rfl,?_⟩
    intro before w after eq
    cases before <;> contradiction
  | cons x xs ih =>
    obtain ⟨query,_,_,_,_,ok,next⟩ := auth
    have front := one_fits ok
    by_cases stop : xs = []
    · subst xs
      simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,writes]
      exact ⟨ok.2.1,front⟩
    obtain ⟨answer,fragment,_,retained,more⟩ := next stop
    have read : x.reads ≠ [] := by
      intro none
      rw [none,empty_retained] at retained
      contradiction
    have done : x.sent = message key x := ok.2.2.1 read
    obtain ⟨pre,fit⟩ := ih more
    rw [List.flatMap_cons,List.flatMap_cons,done]
    refine ⟨(List.prefix_append_right_inj _).mpr pre,?_⟩
    exact concat_fits front fit done

end Harness.Proofs.ServiceObservable
