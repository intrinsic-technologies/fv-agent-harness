import Harness.Spec.Channel.Provider.Reader

set_option autoImplicit false
namespace JobChannel.Provider
open _root_.JobChannel.Harness

variable {α : Type}

def Prints (read : Parser α) (out : α → Tokens) (ok : α → Bool) : Prop :=
  ∀ ts x rest, read ts = some (x,rest) → ts = out x ++ rest ∧ ok x = true

private theorem elements {read : Parser α} {out : α → Tokens} {ok : α → Bool}
    (valid : Prints read out ok) (endTok : Token) (n : Nat)
    {ts rest : Tokens} {xs : List α} (h : many read endTok n ts = some (xs,rest)) :
    ts = join (xs.map out) ++ endTok :: rest ∧ xs.all ok = true ∧ xs ≠ [] := by
  induction n generalizing ts xs with
  | zero => contradiction
  | succ n ih =>
    rw [many] at h
    split at h <;> try contradiction
    rename_i x t tail step
    obtain ⟨rfl,hx⟩ := valid _ _ _ step
    split at h
    · rename_i last
      subst t
      cases h
      simp [join,hx]
    · split at h <;> try contradiction
      rename_i comma
      subst t
      obtain ⟨⟨ys,u⟩,more,e⟩ := Option.map_eq_some_iff.mp h
      cases e
      obtain ⟨eq,all,ne⟩ := ih more
      subst tail
      cases ys with
      | nil => contradiction
      | cons y ys =>
        simp only [List.map_cons,join,List.flatMap_cons,List.cons_append,List.append_assoc]
        simp [hx] at all ⊢
        exact all

theorem series_prints {read : Parser α} {out : α → Tokens} {ok : α → Bool}
    (valid : Prints read out ok) (endTok : Token) (n : Nat)
    {ts rest : Tokens} {xs : List α} (h : series read endTok n ts = some (xs,rest)) :
    ts = join (xs.map out) ++ endTok :: rest ∧ xs.all ok = true := by
  cases ts with
  | nil => contradiction
  | cons t ts =>
    rw [series] at h
    split at h
    · rename_i last
      subst t
      cases h
      exact ⟨rfl,rfl⟩
    · obtain ⟨eq,all,_⟩ := elements valid endTok _ h
      exact ⟨eq,all⟩

def fieldTokens (kv : Bytes × Value) := Token.str kv.1 :: .colon :: kv.2.render

theorem field_prints {read : Parser Value} (h : Prints read Value.render Value.checked) :
    Prints (member read) fieldTokens (fun kv => kv.2.checked) := by
  intro ts kv rest done
  unfold member at done
  split at done <;> try contradiction
  obtain ⟨⟨v,r⟩,ok,eq⟩ := Option.map_eq_some_iff.mp done
  cases eq
  obtain ⟨rfl,valid⟩ := h _ _ _ ok
  exact ⟨rfl,valid⟩

theorem value_prints (budget n : Nat) : Prints (parse budget n) Value.render Value.checked := by
  induction n with
  | zero => intro ts v rest h; contradiction
  | succ n ih =>
    intro ts v rest h
    cases ts with
    | nil => contradiction
    | cons t ts =>
      cases t <;> rw [parse] at h <;> try contradiction
      · obtain ⟨⟨fields,r⟩,done,h⟩ := Option.bind_eq_some_iff.mp h
        unfold makeObject at h
        split at h <;> try contradiction
        rename_i uniq
        cases h
        obtain ⟨eq,all⟩ := series_prints (field_prints ih) _ _ done
        simp only [Value.render,Value.checked,eq,List.cons_append,List.append_assoc,
          uniq,all,Bool.and_self]
        exact ⟨rfl,trivial⟩
      · obtain ⟨⟨vs,r⟩,done,e⟩ := Option.map_eq_some_iff.mp h
        cases e
        obtain ⟨eq,all⟩ := series_prints ih _ _ done
        simp [Value.render,Value.checked,eq,all]
      all_goals cases h <;> simp [Value.render,Value.checked]

theorem document_sound {raw : Bytes} {tree : Value} (h : document raw = some tree) :
    text raw = true ∧ Reads raw.length raw tree.render ∧ tree.checked = true := by
  unfold document at h
  obtain ⟨ts,tokens,rest⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨v,r⟩,done,eq⟩ := Option.bind_eq_some_iff.mp rest
  cases r <;> try contradiction
  cases eq
  obtain ⟨all,checked⟩ := value_prints _ _ _ _ _ done
  rw [List.append_nil] at all
  exact ⟨(lex_sound tokens).1,all ▸ (lex_sound tokens).2,checked⟩

end JobChannel.Provider
