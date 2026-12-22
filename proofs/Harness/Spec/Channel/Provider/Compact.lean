import Harness.Spec.Channel.Provider.Strings

set_option autoImplicit false
namespace JobChannel.Provider
open _root_.JobChannel.Harness

open _root_.JobChannel.Harness.Tools

def Token.encode : Token → Bytes
  | .str b => quoted b
  | .num b => b
  | .leftObj => [123]
  | .rightObj => [125]
  | .leftArr => [91]
  | .rightArr => [93]
  | .comma => [44]
  | .colon => [58]
  | .null => literal "null"
  | .flag true => literal "true"
  | .flag false => literal "false"

def Token.simple : Token → Bool
  | .num _ => false
  | _ => true

def compact (ts : Tokens) := ts.flatMap Token.encode

def Value.encode (v : Value) := compact v.render

def Value.simple (v : Value) := v.render.all Token.simple

private theorem first_nonempty (t : Token) (rest : Bytes) (ok : t.simple = true) :
    ws (t.encode ++ rest) = t.encode ++ rest ∧ t.encode ++ rest ≠ [] := by
  cases t with
  | num => contradiction
  | flag b => cases b <;> exact ⟨rfl,by intro e; cases e⟩
  | str b => exact ⟨rfl,by simp [Token.encode,quoted]⟩
  | _ => exact ⟨rfl,by intro e; cases e⟩

theorem no_space {ts : Tokens} (h : ts.all Token.simple = true) :
    ws (compact ts) = compact ts := by
  cases ts with
  | nil => rfl
  | cons t ts => exact (first_nonempty _ _ (Bool.and_eq_true _ _ |>.mp h).1).1

private theorem next_token {t t' : Token} {r r' : Bytes} {n : Nat} (ok : t.simple = true)
    (normal : ws r = r) (h : next n (t.encode ++ r) = some (t',r')) :
    t' = t ∧ r' = r := by
  cases t with
  | num => contradiction
  | str b =>
    obtain ⟨a,tail⟩ := string_token n b r h
    exact ⟨a,tail.trans normal⟩
  | flag b => cases b <;> cases h <;> exact ⟨rfl,rfl⟩
  | _ => cases h; exact ⟨rfl,rfl⟩

theorem compact_tokens {ts vs : Tokens} {n : Nat} (ok : ts.all Token.simple = true)
    (h : Reads n (compact ts) vs) : vs = ts := by
  induction ts generalizing vs with
  | nil =>
    cases h with
    | endOfInput => rfl
    | token ne => exact (ne rfl).elim
  | cons t ts ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨noWS,ne⟩ := first_nonempty t (compact ts) ok.1
    change Reads n (t.encode ++ compact ts) vs at h
    cases h with
    | endOfInput empty => exact (ne (noWS.symm.trans empty)).elim
    | token _ first rest =>
      rw [noWS] at first
      obtain ⟨rfl,rfl⟩ := next_token ok.1 (no_space ok.2) first
      rw [ih ok.2 rest]

theorem decoded {x y : Value} (simple : x.simple = true) (unique : x.checked = true)
    (h : document x.encode = some y) : y = x := by
  obtain ⟨_,tokens,ok⟩ := document_sound h
  have eq := compact_tokens simple tokens
  exact interpretation tokens (eq ▸ tokens) ok unique

end JobChannel.Provider
