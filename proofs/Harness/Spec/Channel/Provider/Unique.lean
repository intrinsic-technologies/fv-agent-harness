import Harness.Spec.Channel.Provider.Syntax

set_option autoImplicit false
namespace JobChannel.Provider
open _root_.JobChannel.Harness

variable {α : Type} {read : Parser α} {out : α → Tokens}

def Recovered (read : Parser α) (out : α → Tokens) (x : α) : Prop :=
  ∀ r, read (out x ++ r) = some (x,r)

private theorem join_cons (h : Tokens) (ts : List Tokens) (more : ts ≠ []) :
    join (h::ts) = h ++ .comma :: join ts := by
  cases ts
  · contradiction
  · simp [join]

private theorem many_roundtrip {close : Token} (notComma : Token.comma ≠ close)
    (xs : List α) (ne : xs ≠ []) (n : Nat) (enough : xs.length ≤ n)
    (each : ∀ x ∈ xs, Recovered read out x) (tail : Tokens) :
    many read close n (join (xs.map out) ++ close :: tail) = some (xs,tail) := by
  induction xs generalizing n with
  | nil => contradiction
  | cons x xs ih =>
    have one := each _ List.mem_cons_self
    cases n with
    | zero => simp at enough
    | succ n =>
      by_cases empty : xs = []
      · subst xs
        rw [show join ([x].map out) = out x by simp [join],many,one]
        simp
      rw [List.length_cons] at enough
      have rest := ih empty n (by omega) (fun y hy => each y (List.mem_cons_of_mem x hy))
      rw [List.map_cons,join_cons _ _ (by simpa using empty),List.append_assoc,List.cons_append,many,one]
      simp only [notComma,↓reduceIte,rest,Option.map_some]

theorem series_roundtrip {close : Token} (notComma : Token.comma ≠ close)
    (xs : List α) (n : Nat) (enough : xs.length ≤ n)
    (each : ∀ x ∈ xs, Recovered read out x)
    (first : ∀ x ∈ xs, ∃ t ts, out x = t :: ts ∧ t ≠ close) (tail : Tokens) :
    series read close n (join (xs.map out) ++ close :: tail) = some (xs,tail) := by
  cases xs with
  | nil => simp [series,join]
  | cons x xs =>
    obtain ⟨t,ts,hd,ne⟩ := first _ List.mem_cons_self
    have eq := many_roundtrip notComma (x::xs) (by simp) n enough each tail
    rw [List.map_cons,join,hd,List.cons_append,List.cons_append] at eq ⊢
    rw [series,ite_eq_right ne,eq]

private theorem length_bound [SizeOf α] (xs : List α) : xs.length ≤ sizeOf xs := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons a xs ih =>
    simp only [List.length_cons,List.cons.sizeOf_spec]
    omega

private theorem no_end (v : Value) :
    ∃ t ts, v.render = t :: ts ∧ t ≠ .rightArr := by
  cases v <;> rw [Value.render] <;> exact ⟨_,_,rfl,by intro h; cases h⟩

theorem roundtrip (budget n : Nat) (v : Value)
    (wide : sizeOf v ≤ budget) (deep : sizeOf v < n) (ok : v.checked = true) :
    Recovered (parse budget n) Value.render v := by
  induction n generalizing v with
  | zero => omega
  | succ n ih =>
    intro rest
    cases v with
    | obj fs =>
      rw [Value.checked,Bool.and_eq_true,List.all_eq_true] at ok
      simp only [Value.obj.sizeOf_spec] at deep wide
      have hs : ∀ kv ∈ fs, Recovered (member (parse budget n)) fieldTokens kv := by
        intro kv h r
        have lt := member_smaller h
        have eq := ih kv.2 (by omega) (by omega) (ok.2 kv h) r
        simp only [fieldTokens,List.cons_append,member,eq,Option.map_some]
      have recover := series_roundtrip (close := .rightObj) (by decide) fs budget
        (by have := length_bound fs; omega) hs (fun kv _ => ⟨_,_,rfl,by intro h; cases h⟩)
      rw [Value.render,List.cons_append,List.append_assoc,List.singleton_append,parse]
      change (series _ _ _ (join (fs.map fieldTokens) ++ .rightObj :: rest)).bind makeObject = _
      rw [recover,Option.bind_some,makeObject,ite_eq_left ok.1]
    | arr vs =>
      rw [Value.checked,List.all_eq_true] at ok
      simp only [Value.arr.sizeOf_spec] at deep wide
      have hs : ∀ child ∈ vs, Recovered (parse budget n) Value.render child := by
        intro child h
        have := List.sizeOf_lt_of_mem h
        exact ih child (by omega) (by omega) (ok child h)
      have recover := series_roundtrip (close := .rightArr) (by decide) vs budget
        (by have := length_bound vs; omega) hs (fun x _ => no_end x)
      rw [Value.render,List.cons_append,List.append_assoc,List.singleton_append,parse,recover,
        Option.map_some]
    | str _ | num _ | flag _ | null => rw [Value.render]; rfl

theorem interpretation {raw : Bytes} {x y : Value}
    (left : Reads raw.length raw x.render) (right : Reads raw.length raw y.render)
    (hx : x.checked = true) (hy : y.checked = true) : x = y := by
  let width := max (sizeOf x) (sizeOf y)
  have p := roundtrip width (width+1) x (by unfold width; omega) (by unfold width; omega) hx []
  have q := roundtrip width (width+1) y (by unfold width; omega) (by unfold width; omega) hy []
  rw [left.unique right,q] at p
  exact (congrArg Prod.fst (Option.some.inj p)).symm

end JobChannel.Provider
