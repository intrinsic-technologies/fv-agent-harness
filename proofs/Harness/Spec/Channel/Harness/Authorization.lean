import Harness.Spec.Channel.Harness.Core

set_option autoImplicit false
namespace JobChannel.Harness

def batchBytes (items : List Item) := (Frame.reply (serialize items)).bytes

inductive Authorized (c : Config) : Nat → List Record → Bytes → Bytes → List Output → Prop where
  | silent {fuel history net results} : Authorized c fuel history net results []
  | last {fuel history net results} :
      affordable fuel (request c history) →
      Authorized c fuel history net results [.request (request c history)]
  | interrupted {fuel history items rest results issued} :
      affordable fuel (request c history) →
      ValidBatch (prior history) items → readyFor c history (fuel - requestCost (request c history)) items →
      issued <+: commands items →
      Authorized c fuel history (batchBytes items ++ rest) results
        (.request (request c history) :: written issued)
  | round {fuel history records rest tail out} :
      affordable fuel (request c history) →
      ValidBatch (prior history) (records.map Record.item) →
      commands (records.map Record.item) ≠ [] →
      readyFor c history (fuel - requestCost (request c history)) (records.map Record.item) →
      (∀ r ∈ records, r.good) →
      Authorized c (fuel - requestCost (request c history)) (history ++ records) rest tail out →
      Authorized c fuel history (batchBytes (records.map Record.item) ++ rest)
        (resultStream records ++ tail)
        (.request (request c history) :: (written (commands (records.map Record.item)) ++ out))

private theorem accepted_reply {f : Frame} {raw tail : Bytes} {seen : List Bytes}
    {items : List Item} (got : parse .reply raw = .got f tail)
    (normal : f.tag ≠ 0x12) (h : validate seen f.body = some items) :
    ValidBatch seen items ∧ raw = batchBytes items ++ tail := by
  obtain ⟨good, eq⟩ := validate_exact h
  obtain ⟨well, wire⟩ := parse_exact got
  have tag : f.tag = 0x11 := by
    simp only [Frame.ok, Pipe.accepts] at well
    exact ((of_decide_eq_true well).resolve_right fun bad => normal bad.1).1
  have frame : f = Frame.reply (serialize items) := by
    cases f; simp_all [Frame.reply]
  exact ⟨good, by rw [wire, frame]; rfl⟩

theorem core_authorized (c : Config) (fuel : Nat) (history : List Record) (net results : Bytes) :
    Authorized c fuel history net results (core c fuel history net results).writes := by
  induction fuel using Nat.strongRecOn generalizing history net results with
  | ind fuel ih =>
    rw [core]
    split
    · rename_i room
      have less : fuel - requestCost (request c history) < fuel := by
        have h := room.2
        unfold requestCost at h ⊢
        omega
      unfold afterReply
      cases got : parse .reply net with
      | partialFrame | invalid => exact .last room
      | got f rest =>
        simp only
        split
        · exact .last room
        · rename_i normal
          cases hv : validate (prior history) f.body with
          | none => exact .last room
          | some items =>
            have ⟨v, eq⟩ := accepted_reply got normal hv
            simp only
            split
            · exact .last room
            · rename_i active
              split
              · rename_i cap
                have h := serve_agrees items results
                cases hw : serve items results with
                | stopped rc issued =>
                  rw [hw] at h
                  rw [eq]
                  exact .interrupted room v cap h.2
                | finished records tail =>
                  rw [hw] at h
                  obtain ⟨rfl, rfl, good⟩ := h
                  rw [eq]
                  exact .round room v (by simpa using active) cap good (ih _ less _ _ _)
              · exact .last room
    · exact .silent

def writtenIds (out : List Output) := out.filterMap fun o => match o with
  | .request _ => none
  | .command call => some call.id

theorem writtenIds_commands (calls : List Call) :
    writtenIds (written calls) = calls.map Call.id := by
  induction calls with
  | nil => rfl
  | cons c cs ih => exact congrArg (List.cons c.id) ih

theorem prior_append (history r : List Record) :
    prior (history ++ r) = prior history ++ ids (r.map Record.item) := by
  simp [prior, ids, commands]

variable {c : Config} {fuel : Nat} {h : List Record} {net results : Bytes} {out : List Output}

theorem Authorized.fresh (a : Authorized c fuel h net results out)
    (old : (prior h).Nodup) : (prior h ++ writtenIds out).Nodup := by
  induction a with
  | silent | last => simpa [writtenIds, List.filterMap_cons] using old
  | @interrupted fuel h items rest results issued _ valid _ sub =>
    change (prior h ++ writtenIds (written issued)).Nodup
    rw [writtenIds_commands]
    exact valid.2.2.1.sublist ((sub.map Call.id).sublist.append_left _)
  | @round fuel h records rest tail out _ valid _ _ _ _ ih =>
    have hn : (prior (h ++ records)).Nodup := by
      rw [prior_append]
      exact valid.2.2.1
    have hn' := ih hn
    rw [prior_append, List.append_assoc] at hn'
    change (prior h ++ writtenIds (written _ ++ out)).Nodup
    have app (x y : List Output) : writtenIds (x ++ y) = writtenIds x ++ writtenIds y :=
      List.filterMap_append
    rw [app, writtenIds_commands]
    exact hn'

private theorem writes_ok {seen : List Bytes} {items : List Item} {issued : List Call}
    (v : ValidBatch seen items) (sub : issued <+: commands items) :
    ∀ o ∈ written issued, o.frame.ok o.pipe := by
  intro o mem
  obtain ⟨call, hm, rfl⟩ := List.mem_map.mp mem
  exact (valid_command v (sub.subset hm)).2.1

private theorem request_ok {b : Bytes} (h : fits requestMax b.length) :
    (Frame.request b).ok .request := by
  simp only [Frame.ok, Frame.request, Pipe.accepts]
  exact decide_eq_true ⟨trivial,h⟩

theorem Authorized.well_framed (a : Authorized c fuel h net results out) :
    ∀ o ∈ out, o.frame.ok o.pipe := by
  induction a with
  | silent => simp
  | last room => exact List.forall_mem_cons.mpr ⟨request_ok room.1, by simp⟩
  | interrupted room v _ sub =>
    exact List.forall_mem_cons.mpr ⟨request_ok room.1, writes_ok v sub⟩
  | round room v _ _ _ _ ih =>
    exact List.forall_mem_cons.mpr ⟨request_ok room.1,
      List.forall_mem_append.mpr ⟨writes_ok v (List.prefix_refl _), ih⟩⟩

theorem core_guarantees (c : Config) (net results : Bytes) :
    let out := (agent c net results).writes
    Authorized c requestAllowance [] net results out ∧
    (writtenIds out).Nodup ∧ ∀ o ∈ out, o.frame.ok o.pipe := by
  have h := core_authorized c requestAllowance [] net results
  exact ⟨h, h.fresh (by exact List.nodup_nil), h.well_framed⟩

end JobChannel.Harness
