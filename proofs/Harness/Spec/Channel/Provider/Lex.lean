import Harness.Spec.Channel.Harness.Arguments

/-! The bounded provider interface uses the UTF-8 syntax of RFC 8259.
A NUL or an unpaired surrogate is outside this profile. -/
set_option autoImplicit false
namespace JobChannel.Provider
open _root_.JobChannel.Harness

open _root_.JobChannel.Harness.Tools

inductive Token where
  | leftObj | rightObj | leftArr | rightArr | colon | comma
  | str (b : Bytes)
  | num (b : Bytes)
  | flag (x : Bool)
  | null
  deriving DecidableEq, Repr

abbrev Tokens := List Token

def digitByte (b : UInt8) : Bool := 48 ≤ b && b ≤ 57

def numberByte (b : UInt8) : Bool :=
  digitByte b || b == 45 || b == 43 || b == 46 || b == 69 || b == 101

def digits : Bytes → Option Bytes
  | [] => none
  | c :: cs => if digitByte c then some (cs.dropWhile digitByte) else none

def integral : Bytes → Option Bytes
  | 48 :: rest => some rest
  | xs => digits xs

def fraction : Bytes → Option Bytes
  | 46 :: rest => digits rest
  | xs => some xs

def exponent : Bytes → Option Bytes
  | 69 :: rest | 101 :: rest =>
    match rest with
    | 43 :: xs | 45 :: xs => digits xs
    | _ => digits rest
  | xs => some xs

def number (xs : Bytes) : Bool :=
  let unsigned := match xs with | 45 :: tail => tail | _ => xs
  ((integral unsigned).bind fraction).bind exponent == some []

def next (budget : Nat) : Bytes → Option (Token × Bytes)
  | 123 :: xs => some (.leftObj,xs)
  | 125 :: xs => some (.rightObj,xs)
  | 91 :: xs => some (.leftArr,xs)
  | 93 :: xs => some (.rightArr,xs)
  | 44 :: xs => some (.comma,xs)
  | 58 :: xs => some (.colon,xs)
  | 110 :: 117 :: 108 :: 108 :: xs => some (.null,xs)
  | 116 :: 114 :: 117 :: 101 :: xs => some (.flag true,xs)
  | 102 :: 97 :: 108 :: 115 :: 101 :: xs => some (.flag false,xs)
  | 34 :: xs => do
    let (b,r) ← quotedTail budget xs []
    guard (text b)
    return (.str b,r)
  | xs =>
    let b := xs.takeWhile numberByte
    if number b then some (.num b,xs.dropWhile numberByte) else none

def tokensAux (budget : Nat) : Nat → Bytes → Tokens → Option Tokens
  | 0, _, _ => none
  | n+1, raw, acc =>
    let tail := ws raw
    if tail.isEmpty then some acc.reverse
    else
      match next budget tail with
      | none => none
      | some (t,xs) => tokensAux budget n xs (t :: acc)

def lex (raw : Bytes) : Option Tokens :=
  if text raw then tokensAux raw.length (raw.length+1) raw [] else none

inductive Reads (budget : Nat) : Bytes → Tokens → Prop where
  | endOfInput {s : Bytes} (empty : ws s = []) : Reads budget s []
  | token {s r : Bytes} {t : Token} {ts : Tokens}
      (more : ws s ≠ []) (first : next budget (ws s) = some (t,r))
      (rest : Reads budget r ts) : Reads budget s (t :: ts)

theorem Reads.unique {budget : Nat} {raw : Bytes} {a b : Tokens}
    (left : Reads budget raw a) (right : Reads budget raw b) : a = b := by
  induction left generalizing b with
  | endOfInput empty =>
    cases right with
    | endOfInput => rfl
    | token nonempty => exact (nonempty empty).elim
  | token more first rest ih =>
    cases right with
    | endOfInput empty => exact (more empty).elim
    | token _ other tail =>
      rw [first] at other
      cases other
      rw [ih tail]

theorem lex_sound {raw : Bytes} {ts : Tokens} (read : lex raw = some ts) :
    text raw = true ∧ Reads raw.length raw ts := by
  have aux (budget n : Nat) (s : Bytes) (acc : Tokens)
      (h : tokensAux budget n s acc = some ts) :
      ∃ out, ts = acc.reverse ++ out ∧ Reads budget s out := by
    induction n generalizing s acc with
    | zero => contradiction
    | succ n ih =>
      rw [tokensAux] at h
      split at h
      · rename_i empty
        exact ⟨[],(Option.some.inj h).symm.trans (List.append_nil _).symm,
          .endOfInput (List.isEmpty_iff.mp empty)⟩
      rename_i nonempty
      split at h
      · contradiction
      · rename_i t xs step
        obtain ⟨out,rfl,rest⟩ := ih xs (t::acc) h
        exact ⟨t::out,by simp,.token (fun e => nonempty (List.isEmpty_iff.mpr e)) step rest⟩
  unfold lex at read
  split at read <;> try contradiction
  obtain ⟨_,rfl,h⟩ := aux _ _ _ _ read
  exact ⟨by assumption,h⟩

end JobChannel.Provider
