import Harness.Spec.Channel.Provider.Lex

set_option autoImplicit false
namespace JobChannel.Provider
open _root_.JobChannel.Harness

inductive Value where
  | obj (fields : List (Bytes × Value))
  | arr (elems : List Value)
  | str (b : Bytes)
  | num (b : Bytes)
  | flag (x : Bool)
  | null
  deriving Inhabited

abbrev Members := List (Bytes × Value)
abbrev Parser (α : Type) := Tokens → Option (α × Tokens)

def join : List Tokens → Tokens
  | [] => []
  | x :: xs => x ++ xs.flatMap (Token.comma :: ·)

theorem member_smaller {fs : Members} {kv : Bytes × Value} (h : kv ∈ fs) :
    sizeOf kv.2 < 1 + sizeOf fs := by
  have lt := List.sizeOf_lt_of_mem h
  cases kv
  simp only [Prod.mk.sizeOf_spec] at lt
  simp only
  omega

def Value.render : Value → Tokens
  | .obj fs => .leftObj :: (join (fs.map fun kv =>
    .str kv.1 :: .colon :: kv.2.render) ++ [.rightObj])
  | .arr vs => .leftArr :: (join (vs.map Value.render) ++ [.rightArr])
  | .str s => [.str s]
  | .num b => [.num b]
  | .flag x => [.flag x]
  | .null => [.null]
decreasing_by all_goals first | decreasing_tactic | (simp_wf; apply member_smaller; assumption)

def unique (fields : Members) := decide (fields.map Prod.fst).Nodup

def Value.checked : Value → Bool
  | .obj fs => unique fs && fs.all fun kv => kv.2.checked
  | .arr vs => vs.all Value.checked
  | _ => true
decreasing_by all_goals first | decreasing_tactic | (simp_wf; apply member_smaller; assumption)

def member (read : Parser Value) : Parser (Bytes × Value)
  | .str k :: .colon :: r => (read r).map (fun (x,rest) => ((k,x),rest))
  | _ => none

def many {α : Type} (read : Parser α) (close : Token) : Nat → Parser (List α)
  | 0, _ => none
  | n+1, ts =>
    match read ts with
    | some (x,t :: rest) =>
      if t = close then some ([x],rest)
      else if t = .comma then (many read close n rest).map (fun (xs,r) => (x::xs,r))
      else none
    | _ => none

def series {α : Type} (read : Parser α) (close : Token) (budget : Nat) : Parser (List α)
  | [] => none
  | t :: ts => if t = close then some ([],ts) else many read close budget (t :: ts)

def makeObject (p : Members × Tokens) : Option (Value × Tokens) :=
  if unique p.1 then some (.obj p.1,p.2) else none

def parse (budget : Nat) : Nat → Parser Value
  | 0, _ => none
  | n+1, .leftObj :: r => (series (member (parse budget n)) .rightObj budget r).bind makeObject
  | n+1, .leftArr :: r => (series (parse budget n) .rightArr budget r).map (fun (vs,t) => (.arr vs,t))
  | _+1, .str b :: r => some (.str b,r)
  | _+1, .num b :: r => some (.num b,r)
  | _+1, .null :: r => some (.null,r)
  | _+1, .flag b :: r => some (.flag b,r)
  | _, _ => none

def depth := 64

def document (raw : Bytes) : Option Value := do
  let ts ← lex raw
  let (v,[]) ← parse ts.length depth ts | none
  return v

end JobChannel.Provider
