import Harness.Proofs.ProcessOrderingCalls
import Harness.Proofs.Guarantees.ReplyHistory

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true

namespace Harness.Proofs.ProcessOrdering

open Harness.Spec.Headline
open JobChannel (Bytes fits requestMax)
open JobChannel.Harness JobChannel.HTTPS JobChannel.HTTPS.Agent
open JobChannel.HTTPS.Agent.ServiceElf
open JobChannel.Controller (Edition)

variable {r : KernelRun} {k n : Nat}

private theorem delivered (h : History.State) (data fragment : Bytes) :
    (History.deliver h data fragment).2 = [] ∨ (History.deliver h data fragment).2 = data := by
  unfold History.deliver
  split
  · split
    · split
      · split
        · exact .inr rfl
        · split
          · exact .inr rfl
          · exact .inl rfl
      · exact .inl rfl
    · exact .inl rfl
  · exact .inl rfl

private theorem batch {h : History.State} {raw : Bytes} {decoder : History.Decoder}
    (ok : (History.reply decoder h raw).2 ≠ []) :
    (History.reply decoder h raw).2 = (decoder raw).1 := by
  unfold History.reply at ok ⊢
  split at ok
  · rename_i ready
    rw [ite_eq_left ready]
    exact (delivered h _ _).resolve_left ok
  · exact (ok rfl).elim

private theorem normal {prior q body : Bytes} {h next : History.State} {bs : List Bytes}
    (reply : ReplyHistory.Accepted r k n prior h q bs next body) (ed : Edition) :
    ∃ a : Answer, Valid ed ⟨q, Http.response bs, a⟩ ∧ body = a.body := by
  have nonempty : body ≠ [] := by
    intro empty
    have frame := reply.frame
    rw [empty] at frame
    change false = true at frame
    contradiction
  have same : body = (Decode.fn (Http.response bs)).1 := by
    have eq := batch (decoder := Decode.fn) (h := (History.check h q).1) (raw := Http.response bs)
      (by rw [reply.converted]; exact nonempty)
    rw [reply.converted] at eq
    exact eq
  obtain ⟨a,parsed,eq,_⟩ := (Decode.fn_decoded (Http.response bs)).success
    (fun empty => nonempty (same.trans empty))
  refine ⟨a,⟨?_,parsed⟩,same.trans eq⟩
  by_cases ok : fits requestMax q.length ∧ text q = true
  · exact decide_eq_true (And.intro rfl ok.1)
  · exact (reply.admitted (by rw [History.check,ite_eq_right ok]; rfl)).elim

private def entities (groups : List (List Bytes)) : List Bytes :=
  groups.filterMap fun bs =>
    if Http.response bs = [] then none else some (Http.response bs)

private theorem exchanges (r : KernelRun) (k n : Nat) :
    (tlsExchanges r k n).map Prod.snd =
      entities (ServiceObservable.readGroups (tlsAttempts r k n)) := by
  unfold tlsExchanges ServiceObservable.readGroups entities
  generalize tlsAttempts r k n = xs
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : x.reads with
    | nil =>
      have empty : Http.response [] = [] := rfl
      simp only [List.filterMap_cons,List.filter_cons,h,List.reverse_nil,empty,
        ↓reduceIte,List.isEmpty_nil,Bool.not_true,Bool.false_eq_true,ih]
    | cons b blocks =>
      simp only [List.filterMap_cons,List.filter_cons,h,List.isEmpty_cons,Bool.not_false,
        ↓reduceIte,List.map_cons]
      by_cases got : Http.response (b :: blocks).reverse = [] <;>
        simp only [got,↓reduceIte,List.map_cons,ih]

private theorem prepend {α : Type} (front : List α) {xs ys : List α} (h : xs <+: ys) :
    front ++ xs <+: front ++ ys := by
  obtain ⟨more,eq⟩ := h
  exact ⟨more,by rw [List.append_assoc,eq]⟩

private theorem collect {prior input out : Bytes} {h : History.State}
    {groups : List (List Bytes)}
    (ordered : ReplyHistory.Ordered r k n prior h input groups out) (ed : Edition) :
    ∃ ds, Series ed input (entities groups) out ds := by
  induction ordered with
  | pending => exact ⟨[],by simp,List.nil_prefix,List.nil_prefix,List.nil_prefix⟩
  | unavailable sent => exact ⟨[],by simp,List.nil_prefix,List.nil_prefix,sent⟩
  | error _ _ _ sent => exact ⟨[],by simp,List.nil_prefix,List.nil_prefix,sent⟩
  | @writing prior h q requests bs next body out reply sent =>
    obtain ⟨a,ok,eq⟩ := normal reply ed
    refine ⟨[⟨q,Http.response bs,a⟩],List.forall_mem_singleton.mpr ok,?_,?_,?_⟩
    · change (Frame.request q).bytes ++ [] <+: _
      rw [List.append_nil]
      exact List.prefix_append _ _
    · simp only [entities,List.filterMap_cons,reply.parsed,↓reduceIte,List.filterMap_nil]
      exact List.prefix_refl _
    · rw [eq] at sent
      change _ <+: ((Frame.reply a.body).bytes ++ []) ++ JobChannel.HTTPS.failure.bytes
      rw [List.append_nil]
      exact sent.trans (List.prefix_append _ _)
  | @complete prior h q requests bs groups next body out reply _ ih =>
    obtain ⟨ds,tail⟩ := ih
    obtain ⟨a,ok,eq⟩ := normal reply ed
    refine ⟨⟨q,Http.response bs,a⟩ :: ds,List.forall_mem_cons.mpr ⟨ok,tail.valid⟩,
      prepend (Frame.request q).bytes tail.requests,?_,?_⟩
    · unfold entities
      rw [List.filterMap_cons,ite_eq_right reply.parsed]
      exact List.cons_prefix_cons.mpr ⟨rfl,tail.physical⟩
    · rw [eq]
      change _ <+: ((Frame.reply a.body).bytes ++ replyPipe (ds.map Turn.body)) ++ _
      rw [List.append_assoc]
      exact prepend (Frame.reply a.body).bytes tail.written

theorem turns (history : ReplyHistory.AtCut r k n) (ed : Edition) :
    ∃ ds, Series ed (Pipes.taken r k n .request) ((tlsExchanges r k n).map Prod.snd)
      (Pipes.sent r k n .reply) ds := by
  rw [exchanges]
  exact collect history ed

end Harness.Proofs.ProcessOrdering
