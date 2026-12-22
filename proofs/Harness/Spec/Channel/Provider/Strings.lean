import Harness.Spec.Channel.Provider.Unique

/-! The converse proof is deliberately one-sided. Even a string that is
outside the UTF-8 profile cannot be accepted as a different structure. -/
set_option autoImplicit false
namespace JobChannel.Provider
open _root_.JobChannel.Harness

open _root_.JobChannel.Harness.Tools

private def nibble (b : UInt8) : Option Nat := do
  return 16 * (← hexValue (digit (b.toNat/16))) + (← hexValue (digit (b.toNat%16)))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem controls : ∀ b : UInt8, b.toNat < 32 →
    nibble b = some b.toNat ∧ literal (String.singleton (Char.ofNat b.toNat)) = [b] := by
  decide

private theorem control {b : UInt8} (small : b.toNat < 32) (r : Bytes) :
    escaped (117 :: 48 :: 48 :: digit (b.toNat/16) :: digit (b.toNat%16) :: r) =
      if b.toNat = 0 then none else some ([b],r) := by
  obtain ⟨ok,one⟩ := controls b small
  obtain ⟨x,hx,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨y,hy,eq⟩ := Option.bind_eq_some_iff.mp rest
  change some (16*x+y) = some b.toNat at eq
  have unit : codeUnit (48 :: 48 :: digit (b.toNat/16) :: digit (b.toNat%16) :: r)
      = some (b.toNat,r) := by
    simp [codeUnit,show hexValue 48 = some 0 by rfl,hx,hy,Option.some.inj eq]
  simp [escaped,unicode,unit,one,show ¬0xdc00 ≤ b.toNat by omega,show ¬0xd800 ≤ b.toNat by omega]

private theorem one (b : UInt8) (n : Nat) (r acc : Bytes) :
    quotedTail (n+1) (escapeByte b ++ r) acc =
    if b.toNat = 0 then none else quotedTail n r (b::acc) := by
  unfold escapeByte
  split
  · rename_i small
    simp only [List.cons_append,List.nil_append,quotedTail,control small]
    by_cases zero : b.toNat = 0 <;> simp [zero]
  · rename_i high
    have nz : b.toNat ≠ 0 := by omega
    rw [ite_eq_right nz]
    split
    · next special => rcases special with rfl | rfl <;> simp [quotedTail,escaped]
    · next normal =>
      have bound : ¬ b < 32 := fun lt => high lt
      simp [quotedTail,not_or.mp normal,bound]

private theorem literal_string (n : Nat) (b r acc : Bytes) {v rest : Bytes}
    (ok : quotedTail n (escape b ++ 34 :: r) acc = some (v,rest)) :
    v = acc.reverse ++ b ∧ rest = ws r := by
  induction b generalizing n acc with
  | nil =>
    cases n with
    | zero => contradiction
    | succ n => simpa [quotedTail,escape,eq_comm] using ok
  | cons x xs ih =>
    cases n with
    | zero => contradiction
    | succ n =>
      change quotedTail (n+1) ((escapeByte x ++ escape xs) ++ 34 :: r) acc = _ at ok
      rw [List.append_assoc,one] at ok
      split at ok <;> try contradiction
      simpa using ih n _ ok

theorem string_token (budget : Nat) (b r : Bytes) {t : Token} {tail : Bytes}
    (h : next budget (quoted b ++ r) = some (t,tail)) :
    t = .str b ∧ tail = ws r := by
  simp only [quoted,List.append_assoc,List.singleton_append,next] at h
  obtain ⟨⟨v,xs⟩,eq,done⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,_,result⟩ := Option.bind_eq_some_iff.mp done
  cases result
  obtain ⟨left,right⟩ := literal_string budget b r [] eq
  exact ⟨congrArg Token.str left,right⟩

end JobChannel.Provider
