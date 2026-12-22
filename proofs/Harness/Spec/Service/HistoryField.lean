import Harness.Spec.Service.HistorySegment

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1700000
namespace JobChannel.HTTPS.Agent.ServiceElf.History

open _root_.JobChannel.Harness

def eat (input pattern : Bytes) : Option Bytes :=
  if input.take pattern.length = pattern then some (input.drop pattern.length) else none

theorem eat_iff {xs pat ys : Bytes} : eat xs pat = some ys ↔ xs = pat ++ ys := by
  constructor
  · intro h
    unfold eat at h
    split at h <;> try contradiction
    rename_i eq
    rw [← Option.some.inj h]
    exact (List.take_append_drop pat.length xs).symm.trans (by rw [eq])
  · rintro rfl
    simp [eat]

def hex (b : UInt8) : Option Nat :=
  if 48 ≤ b.toNat ∧ b.toNat ≤ 57 then some (b.toNat - 48)
  else if 97 ≤ b.toNat ∧ b.toNat ≤ 102 then some (b.toNat - 87)
  else none

def control (hi lo : UInt8) : Option UInt8 := do
  let x ← hex hi
  let y ← hex lo
  guard (x ≤ 1 ∧ 0 < x+y)
  return (16*x+y).toUInt8

private theorem hex_spec {b : UInt8} {x : Nat} (h : hex b = some x) :
    x < 16 ∧ digit x = b := by
  unfold hex at h
  split at h
  · cases h
    unfold digit
    split <;> constructor <;> first | omega | apply UInt8.toNat_inj.mp; simp only [Nat.toUInt8, UInt8.toNat_ofNat']; omega
  split at h <;> try contradiction
  cases h
  unfold digit
  split <;> constructor <;> first | omega | apply UInt8.toNat_inj.mp; simp only [Nat.toUInt8, UInt8.toNat_ofNat']; omega

theorem control_spec {h l b : UInt8} (ok : control h l = some b) :
    b ≠ 0 ∧ escapeByte b = [92,117,48,48,h,l] := by
  unfold control at ok
  obtain ⟨x,hx,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨y,hy,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,bounded,ok⟩ := Option.bind_eq_some_iff.mp ok
  cases ok
  obtain ⟨_,rfl⟩ := hex_spec hx
  obtain ⟨ly,rfl⟩ := hex_spec hy
  simp [guard] at bounded
  have val : (16*x+y).toUInt8.toNat = 16*x+y := by
    simp only [Nat.toUInt8,UInt8.toNat_ofNat']
    omega
  refine ⟨by intro h; rw [h] at val; change 0 = 16*x+y at val; omega,?_⟩
  rw [escapeByte,val,ite_eq_left (by omega),show (16*x+y)/16 = x by omega,
    show (16*x+y)%16 = y by omega]

def unescape : Bytes → Option (UInt8 × Bytes)
  | 92 :: xs => some (92,xs)
  | 34 :: xs => some (34,xs)
  | 117 :: 48 :: 48 :: hi :: lo :: xs => (control hi lo).map (·,xs)
  | _ => none

theorem unescape_spec {xs ys : Bytes} {b : UInt8} (h : unescape xs = some (b,ys)) :
    b ≠ 0 ∧ 92 :: xs = escapeByte b ++ ys := by
  unfold unescape at h
  split at h
  · cases h; exact ⟨by decide,rfl⟩
  · cases h; exact ⟨by decide,rfl⟩
  · obtain ⟨c,ok,eq⟩ := Option.map_eq_some_iff.mp h
    cases eq
    obtain ⟨nz,spec⟩ := control_spec ok
    rw [spec]
    exact ⟨nz,rfl⟩
  · contradiction

def advance (x : UInt8) (xs : Bytes) : Option (UInt8 × Bytes) :=
  if x.toNat < 32 then none
  else if x = 92 then unescape xs else some (x,xs)

theorem advance_spec {x b : UInt8} {xs ys : Bytes} (quote : x ≠ 34)
    (step : advance x xs = some (b,ys)) :
    b ≠ 0 ∧ x :: xs = escapeByte b ++ ys := by
  unfold advance at step
  split at step <;> try contradiction
  rename_i hi
  split at step
  · subst x; exact unescape_spec step
  rename_i slash
  cases step
  rw [escapeByte,ite_eq_right hi,ite_eq_right (not_or.mpr ⟨quote,slash⟩)]
  exact ⟨by intro h; subst x; exact hi (by decide),rfl⟩

def fieldTail : Nat → Bytes → Option (Bytes × Bytes)
  | _, [] => none
  | 0, b :: xs => if b = 34 then some ([],xs) else none
  | n+1, b :: xs => do
    if b = 34 then return ([],xs)
    let (x,rest) ← advance b xs
    let (ys,tail) ← fieldTail n rest
    return (x :: ys,tail)

def field (limit : Nat) (empty : Bool) (input : Bytes) : Option (Bytes × Bytes) := do
  let tail ← eat input [34]
  let result ← fieldTail limit tail
  guard (empty = true ∨ result.1 ≠ [])
  return result

theorem fieldTail_spec {n : Nat} {input b rest : Bytes} (h : fieldTail n input = some (b,rest)) :
    input = escape b ++ 34 :: rest ∧ b.length ≤ n ∧ 0 ∉ b := by
  induction n generalizing input b with
  | zero =>
    cases input with
    | nil => contradiction
    | cons x xs =>
      rw [fieldTail] at h
      split at h <;> try contradiction
      cases h
      subst x
      exact ⟨rfl,Nat.zero_le _,by simp⟩
  | succ n ih =>
    cases input with
    | nil => contradiction
    | cons x xs =>
      rw [fieldTail] at h
      split at h
      · cases h
        subst x
        exact ⟨rfl,Nat.zero_le _,by simp⟩
      rename_i quote
      obtain ⟨⟨c,tail⟩,ok,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨v,end_⟩,more,h⟩ := Option.bind_eq_some_iff.mp h
      cases h
      obtain ⟨nz,first⟩ := advance_spec quote ok
      obtain ⟨eq,le,valid⟩ := ih more
      refine ⟨?_,Nat.succ_le_succ le,by simp [Ne.symm nz,valid]⟩
      simp only [first,eq,escape,List.flatMap_cons,List.append_assoc]

theorem field_spec {n : Nat} {empty : Bool} {input b rest : Bytes}
    (h : field n empty input = some (b,rest)) :
    input = quoted b ++ rest ∧ b.length ≤ n ∧ 0 ∉ b ∧ (empty = true ∨ b ≠ []) := by
  unfold field at h
  obtain ⟨xs,front,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨result,tail,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,valid,h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  obtain ⟨eq,le,nz⟩ := fieldTail_spec tail
  simp [guard] at valid
  refine ⟨?_,le,nz,by cases empty <;> simp_all⟩
  simp only [eat_iff.mp front,eq,quoted,List.append_assoc,List.cons_append,List.nil_append]

end JobChannel.HTTPS.Agent.ServiceElf.History
