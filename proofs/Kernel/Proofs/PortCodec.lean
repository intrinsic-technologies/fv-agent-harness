import Kernel.Spec.Platform
import Std.Data.String.ToNat

namespace Kernel.Proofs.Direct.PortCodec
open Kernel.Spec.Platform String
open String.Pos.Raw

private def advance (p : Pos.Raw) : List Char → Pos.Raw
  | [] => p
  | c :: cs => advance (p + c) cs

private abbrev pos (xs : List Char) := advance 0 xs

private theorem advance_append (p : Pos.Raw) (xs ys : List Char) :
    advance p (xs ++ ys) = advance (advance p xs) ys := by
  induction xs generalizing p with
  | nil => rfl
  | cons c cs ih => exact ih (p + c)

private theorem advance_idx (p : Pos.Raw) (xs : List Char) :
    (advance p xs).byteIdx = p.byteIdx + (String.ofList xs).utf8ByteSize := by
  induction xs generalizing p with
  | nil => simp [advance]
  | cons c cs ih => simp [advance, ih, Nat.add_assoc]

private theorem advance_ne (p : Pos.Raw) (c : Char) (xs : List Char) :
    p ≠ advance (p + c) xs := by
  rw [Ne, Pos.Raw.ext_iff, advance_idx, byteIdx_add_char]
  have := c.utf8Size_pos
  omega

private theorem getAux (p : Pos.Raw) (xs : List Char) (c : Char) (ys : List Char) :
    Pos.Raw.utf8GetAux (xs ++ c :: ys) p (advance p xs) = c := by
  induction xs generalizing p with
  | nil => simp [advance, Pos.Raw.utf8GetAux]
  | cons a as ih =>
    rw [List.cons_append, Pos.Raw.utf8GetAux, advance, ite_eq_right (advance_ne p a as)]
    exact ih (p + a)

private theorem cursor {s : String} {xs : List Char} {c : Char} {ys : List Char}
    (h : s.toList = xs ++ c :: ys) :
    (pos xs).atEnd s = false ∧ (pos xs).get s = c := by
  constructor
  · have size : s.utf8ByteSize = (String.ofList xs).utf8ByteSize + (c.utf8Size +
        (String.ofList ys).utf8ByteSize) := by
      have eq : s = String.ofList (xs ++ c :: ys) := by rw [← h, ofList_toList]
      rw [eq, ofList_append, ofList_cons, utf8ByteSize_append, utf8ByteSize_append,
        utf8ByteSize_singleton]
    simp only [Pos.Raw.atEnd, size, pos, advance_idx, byteIdx_zero, Nat.zero_add,
      decide_eq_false_iff_not, ge_iff_le]
    have := c.utf8Size_pos
    omega
  · unfold Pos.Raw.get
    rw [h]
    exact getAux 0 xs c ys

private theorem extractPrefix (p : Pos.Raw) (xs ys : List Char) (e : Pos.Raw) :
    Pos.Raw.extract.go₁ (xs ++ ys) p (advance p xs) e =
      Pos.Raw.extract.go₂ ys (advance p xs) e := by
  induction xs generalizing p with
  | nil => cases ys <;> simp only [advance, List.nil_append, Pos.Raw.extract.go₁, ite_true, Pos.Raw.extract.go₂] <;> rfl
  | cons a as ih =>
    rw [List.cons_append, Pos.Raw.extract.go₁, advance, ite_eq_right (advance_ne p a as)]
    exact ih (p + a)

private theorem extractField (p : Pos.Raw) (xs ys : List Char) :
    Pos.Raw.extract.go₂ (xs ++ ys) p (advance p xs) = xs := by
  induction xs generalizing p with
  | nil => cases ys <;> simp [advance, Pos.Raw.extract.go₂]
  | cons a as ih =>
    rw [List.cons_append, Pos.Raw.extract.go₂, advance, ite_eq_right (advance_ne p a as),
      ih (p + a)]

private theorem field {s : String} (xs part ys : List Char)
    (h : s.toList = xs ++ part ++ ys) :
    (pos xs).extract s (pos (xs ++ part)) = String.ofList part := by
  unfold pos
  rw [Pos.Raw.extract, advance_append]
  split
  · rename_i le
    cases part with
    | nil => rfl
    | cons c cs =>
      rw [advance, advance_idx _ cs, byteIdx_add_char] at le
      have := c.utf8Size_pos
      omega
  · rw [h, List.append_assoc, extractPrefix, extractField]

private theorem skipField {s : String} (b : Pos.Raw) (xs part ys : List Char)
    (r : List String) (h : s.toList = xs ++ part ++ ys) (ok : ':' ∉ part) :
    s.splitOnAux ":" b (pos xs) 0 r =
      s.splitOnAux ":" b (pos (xs ++ part)) 0 r := by
  induction part generalizing xs with
  | nil => rw [List.append_nil]
  | cons c cs ih =>
    have ne : c ≠ ':' := fun e => ok (by simp [e])
    have rest : ':' ∉ cs := fun m => ok (List.mem_cons_of_mem _ m)
    obtain ⟨more, get⟩ := cursor (xs := xs) (ys := cs ++ ys) (c := c)
      (by simpa only [List.append_assoc, List.cons_append] using h : s.toList = _)
    have next : (pos xs).next s = pos (xs ++ [c]) := by
      rw [Pos.Raw.next, get]
      unfold pos
      rw [advance_append]
      rfl
    rw [String.splitOnAux, more, ite_eq_right (by decide : false ≠ true), get,
      show (0 : Pos.Raw).get ":" = ':' from rfl, ite_eq_right (mt beq_iff_eq.mp ne),
      unoffsetBy_zero, next, ih (xs ++ [c]) (by simp [h]) rest]
    simp only [List.append_assoc, List.singleton_append]

private theorem splitField {s : String} (xs part ys : List Char) (r : List String)
    (h : s.toList = xs ++ part ++ ':' :: ys) (ok : ':' ∉ part) :
    s.splitOnAux ":" (pos xs) (pos xs) 0 r =
      s.splitOnAux ":" (pos (xs ++ part ++ [':'])) (pos (xs ++ part ++ [':'])) 0
        (String.ofList part :: r) := by
  obtain ⟨more, get⟩ := cursor h
  have next : (pos (xs ++ part)).next s = pos (xs ++ part ++ [':']) := by
    rw [Pos.Raw.next, get]
    unfold pos
    rw [advance_append _ (xs ++ part)]
    rfl
  have back : ((pos (xs ++ part)).next s).unoffsetBy ((0 : Pos.Raw).next ":") =
      pos (xs ++ part) := by
    rw [Pos.Raw.next, get, Pos.Raw.next, show (0 : Pos.Raw).get ":" = ':' from rfl]
    simp [Pos.Raw.ext_iff]
  rw [skipField _ xs part _ r h ok, String.splitOnAux, more, ite_eq_right (by decide : false ≠ true),
    get, show (0 : Pos.Raw).get ":" = ':' from rfl, ite_eq_left (by decide : (':' == ':') = true),
    ite_eq_left (by decide : ((0 : Pos.Raw).next ":").atEnd ":" = true),
    back, next, field _ _ _ h]

private theorem splitLast {s : String} (xs part : List Char) (r : List String)
    (h : s.toList = xs ++ part) (ok : ':' ∉ part) :
    s.splitOnAux ":" (pos xs) (pos xs) 0 r = (String.ofList part :: r).reverse := by
  have stop : (pos (xs ++ part)).atEnd s = true := by
    simp [Pos.Raw.atEnd, pos, advance_idx, ← h]
  have he : s.toList = xs ++ part ++ [] := by rw [List.append_nil, h]
  rw [skipField _ xs part [] r he ok, String.splitOnAux, ite_eq_left stop, field _ _ _ he]

private theorem noColon (n : Nat) : ':' ∉ n.repr.toList := by
  rw [Nat.toList_repr]
  intro h
  exact (by decide : ¬ ':'.isDigit) (Nat.isDigit_of_mem_toDigits (by decide) (by decide) h)

private theorem splitPayload (p : UInt16) (w : Nat) (v : UInt32) :
    (encodePortPayload p w v).splitOn ":" = [p.toNat.repr, w.repr, v.toNat.repr] := by
  let a := p.toNat.repr.toList
  let b := w.repr.toList
  let c := v.toNat.repr.toList
  have h : (encodePortPayload p w v).toList = a ++ ':' :: (b ++ ':' :: c) := by
    change (p.toNat.repr ++ ":" ++ w.repr ++ ":" ++ v.toNat.repr).toList = _
    simp only [String.toList_append, show ":".toList = [':'] from rfl, List.append_assoc,
      List.singleton_append]
    rfl
  rw [String.splitOn, ite_eq_right (by decide : ¬ (":" == "") = true)]
  change (encodePortPayload p w v).splitOnAux ":" (pos []) (pos []) 0 [] = _
  rw [splitField [] a (b ++ ':' :: c) [] h (noColon _),
    splitField ([] ++ a ++ [':']) b c _ (by simp [h]) (noColon _),
    splitLast ([] ++ a ++ [':'] ++ b ++ [':']) c _ (by simp [h]) (noColon _)]
  simp [a, b, c, -Nat.toList_repr]

theorem decode_encode (port : UInt16) (width : Nat) (value : UInt32) :
    decodePortPayload (encodePortPayload port width value) = some (port, width, value) := by
  simp only [decodePortPayload, splitPayload, Nat.toNat?_repr, UInt16.ofNat_toNat,
    UInt32.ofNat_toNat]

theorem read (old : List (String × String)) (port : UInt16) (width : Nat) (value : UInt32) :
    let events := ("platform.io_read", encodePortPayload port width value) :: old
    extractNewPortReads old.length events = [⟨port, width, value⟩] ∧
      extractNewPortWrites old.length events = [] := by
  have count : old.length + 1 - old.length = 1 := by omega
  simp [extractNewPortReads, extractNewPortWrites, extractNewPortEvents, count, decode_encode]

theorem write (old : List (String × String)) (port : UInt16) (width : Nat) (value : UInt32) :
    let events := ("platform.io_write", encodePortPayload port width value) :: old
    extractNewPortReads old.length events = [] ∧
      extractNewPortWrites old.length events = [⟨port, width, value⟩] := by
  have count : old.length + 1 - old.length = 1 := by omega
  simp [extractNewPortReads, extractNewPortWrites, extractNewPortEvents, count, decode_encode]

end Kernel.Proofs.Direct.PortCodec
