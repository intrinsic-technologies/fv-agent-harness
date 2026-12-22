import Harness.Spec.Channel.Harness.Traffic

set_option autoImplicit false
namespace JobChannel.Harness

theorem parse_append {p : Pipe} {raw rest : Bytes} {f : Frame}
    (h : parse p raw = .got f rest) (more : Bytes) :
    parse p (raw ++ more) = .got f (rest ++ more) := by
  obtain ⟨good,eq⟩ := parse_exact h
  rw [eq,List.append_assoc,parse_encoded good]

private theorem prepend {α : Type} (xs : List α) {as bs : List α} (h : as <+: bs) :
    xs ++ as <+: xs ++ bs := by
  obtain ⟨tail,eq⟩ := h
  exact ⟨tail,by rw [List.append_assoc,eq]⟩

def Work.sent : Work → List Call
  | .stopped _ issued => issued
  | .finished records _ => commands (records.map Record.item)

def Extends (extra : Bytes) (larger : Work) : Work → Prop
  | .stopped _ issued => issued <+: larger.sent
  | .finished records tail => larger = .finished records (tail ++ extra)

theorem Work.sent_push (r : Record) (w : Work) :
    (w.push r).sent = r.item.asCall.toList ++ w.sent := by
  cases w <;> cases r <;> simp [push,sent,commands,Record.item,Item.asCall,List.filterMap_cons]

theorem Extends.push {w w' : Work} {extra : Bytes} (h : Extends extra w' w) (r : Record) :
    Extends extra (w'.push r) (w.push r) := by
  cases w with
  | stopped rc issued =>
    change _ ++ issued <+: (w'.push r).sent
    rw [Work.sent_push]
    exact prepend _ h
  | finished records tail =>
    change w' = _ at h
    subst w'
    rfl

private theorem call_first (c : Call) (items : List Item) (b : Bytes) :
    [c] <+: (serve (.call c :: items) b).sent := by
  rw [serve]
  split
  · exact List.prefix_refl _
  · exact List.prefix_refl _
  · split
    · rw [Work.sent_push]
      exact ⟨_,rfl⟩
    · exact List.prefix_refl _

theorem serve_extends (items : List Item) (b extra : Bytes) :
    Extends extra (serve items (b ++ extra)) (serve items b) := by
  induction items generalizing b with
  | nil => rfl
  | cons i is ih =>
    cases i with
    | message a => exact (ih b).push (.message a)
    | call c =>
      have first := call_first c is (b ++ extra)
      rw [serve]
      rw [serve] at first
      rw [serve]
      cases hp : parse .result b with
      | invalid | partialFrame => exact first
      | got f tail =>
        rw [parse_append hp]
        by_cases valid : text f.body = true
        · simpa [valid] using (ih tail).push (.call c f)
        · simp [valid,Extends,Work.sent]

private theorem after_extends (c : Config) (n : Nat) (history : List Record)
    (net results envMore resultMore : Bytes)
    (ih : ∀ h b r, (core c n h b r).writes <+:
      (core c n h (b ++ envMore) (r ++ resultMore)).writes) :
    (afterReply c history n net results (core c n)).writes <+:
      (afterReply c history n (net ++ envMore) (results ++ resultMore) (core c n)).writes := by
  unfold afterReply
  cases hn : parse .reply net with
  | partialFrame | invalid => exact List.nil_prefix
  | got f rest =>
    rw [parse_append hn]
    simp only
    split
    · exact List.prefix_refl _
    cases hv : validate (prior history) f.body with
    | none => exact List.prefix_refl _
    | some items =>
      simp only
      split
      · exact List.prefix_refl _
      split
      case isFalse => exact List.prefix_refl _
      have ext := serve_extends items results resultMore
      cases hw : serve items results with
      | finished records tail =>
        rw [hw] at ext
        simp only [Extends] at ext
        rw [ext]
        exact prepend _ (ih _ _ _)
      | stopped rc issued =>
        rw [hw] at ext
        have agrees := serve_agrees items (results ++ resultMore)
        cases hw' : serve items (results ++ resultMore) with
        | stopped rc' issued' =>
          rw [hw'] at ext
          exact List.IsPrefix.map Output.command ext
        | finished records tail =>
          rw [hw'] at ext agrees
          have same := agrees.1
          change issued <+: commands (records.map Record.item) at ext
          rw [← same] at ext
          exact (List.IsPrefix.map Output.command ext).trans ⟨_,rfl⟩

theorem core_extends (c : Config) (n : Nat) (history : List Record)
    (net results envMore resultMore : Bytes) :
    (core c n history net results).writes <+:
      (core c n history (net ++ envMore) (results ++ resultMore)).writes := by
  induction n using Nat.strongRecOn generalizing history net results with
  | ind n ih =>
    rw [core,core]
    split
    · rename_i room
      have less : n - requestCost (request c history) < n := by
        have h := room.2
        unfold requestCost at h ⊢
        omega
      exact prepend _ (after_extends c _ history net results envMore resultMore (ih _ less))
    · exact List.prefix_refl _

theorem controller_prefix (c : Config) {net net' result result' : Bytes}
    (incoming : net <+: net') (tools : result <+: result') :
    (agent c net result).writes <+: (agent c net' result').writes := by
  obtain ⟨rest,rfl⟩ := incoming
  obtain ⟨tail,rfl⟩ := tools
  exact core_extends _ _ _ _ _ rest tail

end JobChannel.Harness
