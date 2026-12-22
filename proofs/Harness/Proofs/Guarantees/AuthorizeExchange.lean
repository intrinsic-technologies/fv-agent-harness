import Harness.Proofs.Guarantees.AuthorizePayload
import Harness.Proofs.ServiceObservableStream

set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 4096
set_option backward.isDefEq.lazyWhnfCore true
namespace Harness.Proofs.ServiceObservable

open Harness.Spec.Headline Harness.Spec.ServiceSecurity
open JobChannel.HTTPS.Agent JobChannel.HTTPS.Agent.ServiceElf
open JobChannel (Bytes)

variable {r : KernelRun} {k stop start : Nat} {key header body : Bytes}
    {x : TlsExchange} {hs bs pre post ws : List TlsWrite} {w : TlsWrite}

private def partAt (header body : Bytes) (i : Nat) : Bytes :=
  if i < header.length then header.drop i else body.drop (i - header.length)

private def Chunk (r : KernelRun) (start : Nat) (header body : Bytes)
    (pre : List TlsWrite) (w : TlsWrite) (post : List TlsWrite) : Prop :=
  let rest := partAt header body (pre.flatMap TlsWrite.accepted).length
  w.bytes = rest.take 16384 ∧ Offered r start rest w ∧ (post ≠ [] → Paid w)

private theorem inHeader (h : BufferAt r start header pre w)
    (pay : post ≠ [] → Paid w) : Chunk r start header body pre w post := by
  have nz := h.entry.args.bound.1
  rw [List.length_take,List.length_drop] at nz
  have lt : (pre.flatMap TlsWrite.accepted).length < header.length := by omega
  simp only [Chunk,partAt,lt,↓reduceIte]
  exact ⟨h.bytes,h.entry,pay⟩

private theorem inBoth (head : PaidWrites r start header hs [])
    (tail : SendCut r start body bs) (seen : SampledList r k stop (hs ++ bs))
    (whereAt : hs ++ bs = pre ++ w :: post) : Chunk r start header body pre w post := by
  obtain ⟨left,right⟩ := seen.split
  rcases splitBuffers whereAt with ⟨suffix,eq⟩ | ⟨before,rfl,eq⟩
  · obtain ⟨entry,pay⟩ := (head.account left).2 pre w suffix eq
    exact inHeader entry (fun _ => pay)
  · have full := head.complete left
    obtain ⟨entry,pay⟩ := tail.bufferAt right eq
    simp only [Chunk,partAt,List.flatMap_append,full,List.length_append]
    rw [ite_eq_right (by omega),Nat.add_sub_cancel_left]
    exact ⟨entry.bytes,entry.entry,pay⟩

private theorem position (order : SendOrder r key x)
    (seen : SampledList r k stop x.writes.reverse)
    (whereAt : x.writes.reverse = pre ++ w :: post) :
    Chunk r x.tick (Http.header key x.body.length) x.body pre w post := by
  cases order with
  | header trace silent =>
    obtain ⟨entry,pay⟩ := trace.bufferAt seen whereAt
    exact inHeader entry pay
  | body split head tail silent =>
    rw [split] at whereAt seen
    exact inBoth head tail seen whereAt
  | sent split head tail =>
    rw [split] at whereAt seen
    exact inBoth head (.between tail) seen whereAt

private theorem payloadFits (h : Chunk r start header body pre w post) :
    w.bytes <+: (header ++ body).drop (pre.flatMap TlsWrite.accepted).length := by
  rw [h.1]
  unfold partAt
  split
  · rename_i lt
    rw [List.drop_append_of_le_length (Nat.le_of_lt lt)]
    exact (List.take_prefix _ _).trans (List.prefix_append _ _)
  · rename_i ge
    have eq := Nat.add_sub_of_le (Nat.le_of_not_gt ge)
    conv => rhs; arg 1; rw [← eq]
    rw [← List.drop_drop,List.drop_left]
    exact List.take_prefix _ _

private theorem prefixStep {xs ys zs : Bytes} (earlier : xs <+: zs)
    (now : ys <+: zs.drop xs.length) : xs ++ ys <+: zs := by
  obtain ⟨tail,rfl⟩ := earlier
  rw [List.drop_left] at now
  exact (List.prefix_append_right_inj _).mpr now

private theorem acceptedFit {msg : Bytes} (h : fits ws.reverse msg) :
    ws.reverse.flatMap TlsWrite.accepted <+: msg := by
  induction ws with
  | nil => exact ⟨msg,rfl⟩
  | cons w ws ih =>
    rw [List.reverse_cons] at h ⊢
    have prev : fits ws.reverse msg := by
      intro before v after eq
      exact h before v (after ++ [w]) (by rw [eq,List.append_assoc,List.cons_append])
    rw [List.flatMap_append,List.flatMap_singleton]
    exact prefixStep (ih prev) ((List.take_prefix _ _).trans (h ws.reverse w [] rfl))

private theorem offeredFit {msg : Bytes} (h : fits x.writes.reverse msg) :
    x.offered <+: msg := by
  unfold TlsExchange.offered
  cases eq : x.writes with
  | nil => exact ⟨msg,rfl⟩
  | cons w ws =>
    rw [eq,List.reverse_cons] at h
    have prev : fits ws.reverse msg := by
      intro before v after eq
      exact h before v (after ++ [w]) (by rw [eq,List.append_assoc,List.cons_append])
    exact prefixStep (acceptedFit prev) (h ws.reverse w [] rfl)

theorem SendOrder.authorized {n : Nat} (order : SendOrder r key x)
    (post : x ∈ tlsAttempts r k n) : x.Authorized r key := by
  have seen : SampledList r k (k+n) x.writes.reverse :=
    fun _ h => sampledWrite post (List.mem_reverse.mp h)
  have fit : fits x.writes.reverse (message key x) :=
    fun _ _ _ eq => payloadFits (position order seen eq)
  refine ⟨offeredFit fit,acceptedFit fit,?_,?_⟩
  · intro read
    cases order with
    | header _ silent | body _ _ _ silent => exact (read silent).elim
    | sent split head tail =>
      rw [split] at seen
      rw [TlsExchange.sent,split,List.flatMap_append,head.complete seen.split.1,
        tail.complete seen.split.2]
  · intro before w after eq
    obtain ⟨bs,entry,pay⟩ := position order seen eq
    refine ⟨bs,?_,entry.verified,entry.setup,pay⟩
    rw [bs]
    exact entry.args

end Harness.Proofs.ServiceObservable
