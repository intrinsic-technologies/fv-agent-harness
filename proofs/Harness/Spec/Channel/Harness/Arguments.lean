import Harness.Spec.Channel.Harness.Transcript

set_option autoImplicit false
namespace JobChannel.Harness.Tools

def whitespace (b : UInt8) : Bool := b == 32 || b == 9 || b == 10 || b == 13
def ws (s : Bytes) := s.dropWhile whitespace

def hexValue (b : UInt8) : Option Nat :=
  let n := b.toNat
  if 48 ≤ n ∧ n ≤ 57 then some (n - 48)
  else if 97 ≤ n ∧ n ≤ 102 then some (n - 87)
  else if 65 ≤ n ∧ n ≤ 70 then some (n - 55)
  else none

def codeUnit : Bytes → Option (Nat × Bytes)
  | a :: b :: c :: d :: rest => do
    return (4096 * (← hexValue a) + 256 * (← hexValue b) +
      16 * (← hexValue c) + (← hexValue d), rest)
  | _ => none

def unicode (s : Bytes) : Option (Bytes × Bytes) := do
  let (x, tail) ← codeUnit s
  if x = 0 ∨ (0xdc00 ≤ x ∧ x ≤ 0xdfff) then none
  else if 0xd800 ≤ x ∧ x ≤ 0xdbff then
    let 92 :: 117 :: rest := tail | none
    let (y, rest) ← codeUnit rest
    if 0xdc00 ≤ y ∧ y ≤ 0xdfff then
      return (literal (String.singleton (Char.ofNat (0x10000 + (x-0xd800)*1024 + (y-0xdc00)))), rest)
    else none
  else return (literal (String.singleton (Char.ofNat x)), tail)

def escaped : Bytes → Option (Bytes × Bytes)
  | 34 :: xs => some ([34],xs)
  | 47 :: xs => some ([47],xs)
  | 92 :: xs => some ([92],xs)
  | 98 :: xs => some ([8],xs)
  | 102 :: xs => some ([12],xs)
  | 110 :: xs => some ([10],xs)
  | 114 :: xs => some ([13],xs)
  | 116 :: xs => some ([9],xs)
  | 117 :: xs => unicode xs
  | _ => none

def quotedTail : Nat → Bytes → Bytes → Option (Bytes × Bytes)
  | 0, _, _ => none
  | _+1, 34 :: xs, acc => some (acc.reverse, ws xs)
  | n+1, 92 :: xs, acc =>
    match escaped xs with
    | none => none
    | some (b,rest) => quotedTail n rest (b.reverse ++ acc)
  | n+1, b :: xs, acc =>
    if b < 32 then none else quotedTail n xs (b :: acc)
  | _, [], _ => none

def quotedField (s : Bytes) : Option (Bytes × Bytes) := do
  let 34 :: tail := ws s | none
  quotedTail tail.length tail []

abbrev Fields := List (Bytes × Bytes)

def field (s : Bytes) : Option ((Bytes × Bytes) × Bytes) := do
  let (k, 58 :: rest) ← quotedField s | none
  let (v, tail) ← quotedField rest
  return ((k,v),tail)

def object (raw : Bytes) : Option Fields := do
  if !(text raw) || raw.length > argsMax then none else
  let 123 :: s := ws raw | none
  let (a, tail) ← field s
  match tail with
  | 125 :: rest => if (ws rest).isEmpty then some [a] else none
  | 44 :: rest =>
    let (b, 125 :: endBytes) ← field rest | none
    if (ws endBytes).isEmpty then some [a,b] else none
  | _ => none

def keys : Tool → List Bytes
  | .rename => [literal "from", literal "to"]
  | .chmod => [literal "path", literal "mode"]
  | .writeFile => [literal "path", literal "content"]
  | _ => [literal "path"]

def arrange (t : Tool) (xs : Fields) : Option Fields :=
  if xs.map Prod.fst = keys t then some xs
  else if xs.reverse.map Prod.fst = keys t then some xs.reverse
  else none

theorem schema {t : Tool} {xs ys : Fields} (accepted : arrange t xs = some ys) :
    xs.Perm ys ∧ ys.map Prod.fst = keys t ∧ (xs.map Prod.fst).Nodup := by
  have unique : (keys t).Nodup := by cases t <;> decide
  unfold arrange at accepted
  split at accepted
  · rename_i h
    cases accepted
    exact ⟨.refl _, h, h.symm ▸ unique⟩
  · split at accepted
    · rename_i h
      cases accepted
      refine ⟨List.reverse_perm _ |>.symm, h, ?_⟩
      rw [List.map_reverse] at h
      rw [← List.reverse_reverse (xs.map Prod.fst), h]
      cases t <;> decide
    · contradiction

end JobChannel.Harness.Tools
