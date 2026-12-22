import Harness.Spec.Channel.HTTPS.Service

set_option autoImplicit false
namespace JobChannel.HTTPS
open _root_.JobChannel.Harness Provider

variable {j : Settings} {reply : Receipts} {s : Book} {p : Post}

def pending : Phase → List Bytes
  | .ready xs => ids xs
  | .reading _ => []
  | .done => []

def callIds (s : Book) : List Bytes := s.replies.flatMap fun d => ids d.answer.items

theorem Session.idAccounting (ok : Session j reply s) :
    callIds s = prior s.history ++ pending s.phase ∧ (callIds s).Nodup := by
  induction ok with
  | start => exact ⟨rfl,.nil⟩
  | send _ h ih =>
    refine ⟨?_,ih.2⟩
    rw [h.ready,pending] at ih
    simpa only [callIds,Book.send,prior_append,pending,List.append_nil] using ih.1
  | @accept s p raw a _ h ih =>
    have eq := ih.1
    rw [h.reading,pending,List.append_nil] at eq
    have next : callIds (s.accept p raw a) = prior s.history ++ ids a.items := by
      simp only [callIds,Book.accept,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
        List.append_nil] at eq ⊢
      rw [eq]
    rw [next]
    refine ⟨?_,h.fresh⟩
    simp only [Book.accept]
    split
    · rename_i none
      have zero := List.isEmpty_iff.mp none
      simp [ids,zero,pending]
    · rfl

def Accounted (j : Settings) (reply : Receipts) (log : List Post) (p : Post) : Prop :=
  ∃ old rs, Session j reply old ∧ old.log ++ [p] <+: log ∧
    Permit j old rs p.body ∧ old.next j rs p.body = p

theorem Accounted.extend {log : List Post} (ok : Accounted j reply log p)
    (last : Post) : Accounted j reply (log ++ [last]) p := by
  obtain ⟨old,rs,initial,sub,more⟩ := ok
  exact ⟨old,rs,initial,sub.trans (List.prefix_append _ _),more⟩

theorem Session.sent (ok : Session j reply s) : ∀ p ∈ s.log, Accounted j reply s.log p := by
  induction ok with
  | start => simp [emptyBook]
  | accept _ _ ih => exact ih
  | send prev h ih =>
    intro p mem
    rcases List.mem_append.mp mem with old | here
    · exact (ih p old).extend _
    · obtain rfl := List.mem_singleton.mp here
      exact ⟨_,_,prev,List.prefix_rfl,h,rfl⟩

theorem Accounted.fixed {log : List Post} (ok : Accounted j reply log p) :
    p.site = j.site ∧ p.runId = j.runId ∧
    fits requestMax p.query.length ∧ fits (4*replyMax) p.body.length := by
  obtain ⟨old,rs,_,_,permit,eq⟩ := ok
  rw [← eq]
  exact ⟨rfl,rfl,permit.querySize,permit.entitySize⟩

theorem Accounted.content {log : List Post} (ok : Accounted j reply log p)
    (fixed : Fixed j.cfg j.schema) :
    ∃ old rs, Session j reply old ∧ Permit j old rs p.body ∧
      old.log ++ [p] <+: log ∧ p.turn = old.log.length ∧
      p.query = (tree j.cfg j.schema (old.history ++ rs)).encode ∧
      (∀ v, document p.query = some v → v = tree j.cfg j.schema (old.history ++ rs)) ∧
      (∀ v, Reads p.body.length p.body v.render → v.checked = true →
        v = payload j.cfg j.schema (old.past ++ outputs rs)) := by
  obtain ⟨old,rs,prev,sub,permit,eq⟩ := ok
  have query := congrArg Post.query eq
  change request j.cfg (old.history ++ rs) = p.query at query
  refine ⟨old,rs,prev,permit,sub,(congrArg Post.turn eq).symm,
    query.symm.trans (request_bytes fixed _),?_,?_⟩
  · rw [← query]
    exact fun _ h => request_value fixed h
  · exact fun _ => permit.spliced.unique fixed
      (by simp only [List.all_append,prev.checked,outputs_checked,Bool.and_self])

theorem Session.accepted (ok : Session j reply s) :
    ∀ d ∈ s.replies, reply d.post d.raw ∧ Accepted j.cfg.model d.raw d.answer := by
  induction ok with
  | start => simp [emptyBook]
  | send _ _ ih => exact ih
  | accept _ h ih =>
    intro d mem
    rcases List.mem_append.mp mem with old | here
    · exact ih d old
    · obtain rfl := List.mem_singleton.mp here
      exact ⟨h.channel,decode_sound h.parsed⟩

theorem Session.delivered (ok : Session j reply s) {d : Delivery} (mem : d ∈ s.replies) :
    Accounted j reply s.log d.post ∧ reply d.post d.raw ∧
      Accepted j.cfg.model d.raw d.answer := by
  refine ⟨ok.sent _ ?_,ok.accepted d mem⟩
  rw [← ok.aligned]
  exact List.mem_append_left _ (List.mem_map_of_mem mem)

theorem Session.singleUse (ok : Session j reply s) :
    (s.log.map Post.turn).Nodup ∧ (s.replies.map (fun d => d.post.turn)).Nodup ∧
      (callIds s).Nodup := by
  rw [ok.budget.1,ok.ordered]
  exact ⟨List.nodup_range,List.nodup_range,ok.idAccounting.2⟩

end JobChannel.HTTPS
