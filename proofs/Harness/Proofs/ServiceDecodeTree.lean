import Harness.Proofs.ServiceDecodeTreeLex

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
namespace JobChannel.HTTPS.Agent.ServiceElf.Decode.Doc
open _root_.JobChannel.Harness _root_.JobChannel.Harness.Tools Provider _root_.JobChannel.HTTPS.Agent.ServiceElf.History
open Controller.UTF8
variable {bs xs ys tail pre acc r : Bytes} {ts us : Tokens} {k n : Nat} {b : UInt8}

inductive Deep : Nat → Value → Prop where
  | obj {d : Nat} {fs : Members} (ok : (fs.map Prod.fst).Nodup)
      (kids : ∀ kv ∈ fs, Deep d kv.2) : Deep (d+1) (.obj fs)
  | arr {d : Nat} {vs : List Value} (kids : ∀ v ∈ vs, Deep d v) : Deep (d+1) (.arr vs)
  | str {d : Nat} {bs : Bytes} : Deep (d+1) (.str bs)
  | num {d : Nat} {bs : Bytes} : Deep (d+1) (.num bs)
  | null {d : Nat} : Deep (d+1) .null
  | flag {d : Nat} {b : Bool} : Deep (d+1) (.flag b)

private theorem joinedBounds {α : Type} (f : α → Tokens) (xs : List α) :
    xs.length ≤ (join (xs.map f)).length + 1 ∧
    ∀ x ∈ xs, (f x).length ≤ (join (xs.map f)).length := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    cases xs with
    | nil => simp [join]
    | cons b xs =>
      have eq : join ((a::b::xs).map f) = f a ++ .comma :: join ((b::xs).map f) := by simp [join]
      rw [eq,List.length_append]
      simp only [List.length_cons] at ih ⊢
      refine ⟨by omega,?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl|mem
      · omega
      · have := ih.2 x mem; omega

theorem Deep.recover {v : Value} (p : Deep k v) (room : v.render.length ≤ n) :
    Provider.Recovered (Provider.parse n k) Value.render v := by
  induction p with
  | @obj d fs valid _ ih =>
    have sizes := joinedBounds fieldTokens fs
    rw [Value.render,List.length_cons,List.length_append] at room
    change (join (fs.map fieldTokens)).length + 1 + 1 ≤ n at room
    have fields : ∀ kv ∈ fs, Provider.Recovered (Provider.member (Provider.parse n d)) fieldTokens kv := by
      intro kv mem rest
      have bound := sizes.2 kv mem
      rw [fieldTokens,List.length_cons,List.length_cons] at bound
      have r := ih kv mem (by omega) rest
      simp only [fieldTokens,List.cons_append,Provider.member,r,Option.map_some]
    have recover := series_roundtrip (close := .rightObj) (by decide) fs n
      (by omega) fields (fun _ _ => ⟨_,_,rfl,by intro h; cases h⟩)
    have unique : Provider.unique fs = true := decide_eq_true valid
    intro rest
    rw [Value.render,List.cons_append,List.append_assoc,List.singleton_append,Provider.parse]
    change (series _ _ _ (join (fs.map fieldTokens) ++ .rightObj :: rest)).bind makeObject = _
    rw [recover,Option.bind_some,makeObject,ite_eq_left unique]
  | @arr d vs _ ih =>
    have sizes := joinedBounds Value.render vs
    rw [Value.render,List.length_cons,List.length_append] at room
    have one : ∀ v ∈ vs, Provider.Recovered (Provider.parse n d) Value.render v := by
      intro x mem
      have := sizes.2 x mem
      exact ih x mem (by omega)
    have first : ∀ v ∈ vs, ∃ t ts, v.render = t :: ts ∧ t ≠ .rightArr := by
      intro x _
      cases x <;> rw [Value.render] <;> exact ⟨_,_,rfl,by intro h; cases h⟩
    have recover := series_roundtrip (close := .rightArr) (by decide) vs n (by omega) one first
    intro rest
    rw [Value.render,List.cons_append,List.append_assoc,List.singleton_append,Provider.parse,
      recover,Option.map_some]
  | str | num | null | flag => intro rest; rw [Value.render]; rfl

theorem Deep.document {raw : Bytes} {v : Value} (p : Deep 64 v)
    (bytes : TokenSpan raw v.render) : Provider.document raw = some v := by
  have parsed := p.recover (Nat.le_refl _) []
  rw [List.append_nil] at parsed
  rw [Provider.document,bytes.lex]
  simp only [bind,Option.bind_some,depth,parsed]
  rfl

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Doc
