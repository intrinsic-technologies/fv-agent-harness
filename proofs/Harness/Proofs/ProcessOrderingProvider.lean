import Harness.Proofs.ProcessOrderingCalls

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1100000
set_option backward.isDefEq.lazyWhnfCore true
namespace Harness.Proofs.ProcessOrdering
open Harness.Spec.Headline
open JobChannel (Bytes)
open JobChannel.Harness JobChannel.HTTPS JobChannel.HTTPS.Agent
open JobChannel.Controller (Edition owner)

variable {r : KernelRun} {k n : Nat} {ed : Edition} {ds : List Turn}
    {xs : List (Bytes × Bytes)} {server : ProviderLog}

private theorem extendIndex {α : Type} {us vs : List α} {x : α} {i : Nat}
    (sub : us <+: vs) (pos : us[i]? = some x) : vs[i]? = some x := by
  obtain ⟨_,eq⟩ := sub
  rw [← eq,List.getElem?_append_left (List.getElem?_eq_some_iff.mp pos).choose,pos]

private theorem frameLengths (fs : List Frame) : fs.length ≤ (stream fs).length := by
  induction fs with
  | nil => exact Nat.zero_le _
  | cons f fs ih =>
    change fs.length + 1 ≤ (f.bytes ++ stream fs).length
    rw [List.length_append,Frame.bytes,List.length_append]
    have header : f.header.length = 5 := rfl
    omega

private theorem drainRequests {fs : List Frame} (ok : ∀ f ∈ fs, f.ok .request)
    {input : Bytes} (part : stream fs <+: input) :
    fs <+: drain .request input.length input := by
  suffices ∀ n, fs.length ≤ n → fs <+: drain .request n input by
    exact this _ (Nat.le_trans (frameLengths fs) part.length_le)
  induction fs generalizing input with
  | nil => intro n h; exact List.nil_prefix
  | cons f fs ih =>
    obtain ⟨good,more⟩ := List.forall_mem_cons.mp ok
    obtain ⟨tail,eq⟩ := part
    change (f.bytes ++ stream fs) ++ tail = input at eq
    rw [List.append_assoc] at eq
    subst input
    rintro (_|n) le
    · simp at le
    rw [drain,parse_encoded good]
    exact List.cons_prefix_cons.mpr ⟨rfl,ih more (List.prefix_append _ _) n (Nat.le_of_succ_le_succ le)⟩

private theorem requestsRead {input : Bytes}
    (valid : ∀ d ∈ ds, Valid ed d) (part : stream (ds.map Turn.request) <+: input) :
    ds.map Turn.request <+: drain .request input.length input := by
  refine drainRequests ?_ part
  intro f mem
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp mem
  exact (valid d hd).input

private theorem decoded (valid : ∀ d ∈ ds, Valid ed d) :
    (ds.map Turn.raw).flatMap (askedFor ed) = ds.flatMap Turn.calls := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    obtain ⟨first,rest⟩ := List.forall_mem_cons.mp valid
    change askedFor ed d.raw ++ (ds.map Turn.raw).flatMap (askedFor ed) =
      commands d.answer.items ++ ds.flatMap Turn.calls
    rw [ih rest,askedFor,first.parsed]

private theorem location {i : Nat} {c : Call}
    (valid : ∀ d ∈ ds, Valid ed d) (physical : ds.map Turn.raw <+: xs.map Prod.snd)
    (pos : (ds.flatMap Turn.calls)[i]? = some c) :
    ∃ j d off body, ds[j]? = some d ∧ xs[j]? = some (body,d.raw) ∧
      d.calls[off]? = some c ∧
      i = ((xs.take j).flatMap fun p => askedFor ed p.2).length + off := by
  induction ds generalizing xs i with
  | nil => simp at pos
  | cons d ds ih =>
    cases xs with
    | nil => simp at physical
    | cons p xs =>
      obtain ⟨head,more⟩ := List.forall_mem_cons.mp valid
      rw [List.map_cons,List.map_cons,List.cons_prefix_cons] at physical
      rcases p with ⟨body,raw⟩
      obtain ⟨rfl,tail⟩ : d.raw = raw ∧ ds.map Turn.raw <+: xs.map Prod.snd := physical
      rw [List.flatMap_cons] at pos
      by_cases here : i < d.calls.length
      · rw [List.getElem?_append_left here] at pos
        exact ⟨0,d,i,body,rfl,rfl,pos,(Nat.zero_add i).symm⟩
      rw [List.getElem?_append_right (Nat.le_of_not_lt here)] at pos
      obtain ⟨j,x,off,b,hd,hp,hc,len⟩ := ih more tail pos
      refine ⟨j+1,x,off,b,hd,hp,hc,?_⟩
      rw [List.take_succ_cons,List.flatMap_cons,List.length_append]
      have eq : askedFor ed d.raw = d.calls := by simp only [askedFor,head.parsed,Turn.calls]
      change i = (askedFor ed d.raw).length + _ + off
      rw [eq]
      omega

theorem provider (frames : Pipes.Frames r k n) (emits : Core.Emits r k n (owner ed))
    (series : Series ed (Pipes.taken r k n .request) (xs.map Prod.snd)
      (Pipes.sent r k n .reply) ds)
    (auth : ∀ turn body raw, xs[turn]? = some (body,raw) →
      server responses (label r k) turn body raw) :
    OrderedCommands r k n ed server xs := by
  obtain ⟨sent,cs,sub,eq,unique⟩ := calls frames emits series
  refine ⟨(frames.account .command).2.1,?_,cs,eq,unique,?_⟩
  · have offered := flattenPrefix series.physical (askedFor ed)
    rw [decoded series.valid,List.flatMap_map] at offered
    exact sent.trans (flattenPrefix (offered.map Call.frame) Frame.bytes)
  intro i c atI
  obtain ⟨j,d,off,body,pos,entry,item,len⟩ :=
    location series.valid series.physical (extendIndex sub atI)
  have parsed := (series.valid d (List.mem_of_getElem? pos)).parsed
  have checked := decode_sound parsed
  obtain ⟨fields,field,names⟩ := checked.origin (c := c)
    ⟨_,_,checked.valid,rfl,List.mem_of_getElem? item⟩
  have request := extendIndex
    (requestsRead series.valid series.requests)
    (show (ds.map Turn.request)[j]? = some d.request by rw [List.getElem?_map,pos]; rfl)
  have listed := visible ((frames.account .request).2.1.trans emits.requests)
    (Pipes.taken r k n .request).length
  exact ⟨j,off,body,d.raw,d.query,d.answer,fields,entry,request,extendIndex listed request,
    auth _ _ _ entry,parsed,field,names,item,len⟩

end Harness.Proofs.ProcessOrdering
