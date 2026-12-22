import Harness.Spec.Channel.Harness.Arguments
import Harness.Spec.Channel.Harness.Execution

/-! Program output and the behavior of an executed program remain untrusted. -/
set_option autoImplicit false
namespace JobChannel.Harness.Tools

def partOK (p : Bytes) : Bool :=
  !p.isEmpty && decide (p.length ≤ 60) && text p && !p.contains 47 &&
  p != literal "." && p != literal ".."

structure Path where
  parts : List Bytes
  deriving DecidableEq, Repr

def Path.bytes (p : Path) := literal "/work" ++ p.parts.flatMap fun x => 47 :: x

def UnderWork (t : Tool) (p : Path) : Prop :=
  p.bytes.length ≤ 255 ∧ (t = .listDir ∨ p.parts ≠ []) ∧ p.parts.all partOK = true

instance (t : Tool) (p : Path) : Decidable (UnderWork t p) := by unfold UnderWork; infer_instance

inductive Place where
  | absolute
  | work (rev : List Bytes)
  deriving Repr

def component (stack : Place) (part : String) : Option Place :=
  if part.isEmpty || part == "." then some stack else
  match stack with
  | .absolute => if part = "work" then some (.work []) else none
  | .work parts =>
    if part = ".." then
      match parts with
      | [] => none
      | _ :: rest => some (.work rest)
    else if partOK (literal part) then some (.work (literal part :: parts)) else none

def simplify (input : Bytes) : Option Path := do
  if input.isEmpty || input.length > 255 || input.contains 0 then none else
  let s ← String.fromUTF8? ⟨input.toArray⟩
  let start := if s.startsWith "/" then Place.absolute else .work []
  let .work ps ← (s.splitOn "/").foldlM component start | none
  return ⟨ps.reverse⟩

def resolve (t : Tool) (input : Bytes) : Option Path :=
  (simplify input).bind fun p => if UnderWork t p then some p else none

theorem resolved {t : Tool} {raw : Bytes} {p : Path} (ok : resolve t raw = some p) :
    simplify raw = some p ∧ UnderWork t p := by
  obtain ⟨q, h, check⟩ := Option.bind_eq_some_iff.mp ok
  split at check
  · cases check; exact ⟨h, by assumption⟩
  · contradiction

theorem canonical {t : Tool} {p : Path} (ok : UnderWork t p) :
    literal "/work" <+: p.bytes ∧ p.bytes.length ≤ 255 ∧
    (p.parts = [] → t = .listDir) ∧
    ∀ x ∈ p.parts, 0 < x.length ∧ x.length ≤ 60 ∧ text x = true ∧
      (47 : UInt8) ∉ x ∧ x ≠ literal "." ∧ x ≠ literal ".." := by
  refine ⟨⟨_,rfl⟩, ok.1, fun empty => ok.2.1.resolve_right (by simp [empty]), ?_⟩
  intro x mem
  have h := List.all_eq_true.mp ok.2.2 x mem
  simp [partOK, List.length_pos_iff] at h ⊢
  simpa only [and_assoc] using h

def arg (fields : Fields) (i : Nat) : Bytes := (fields[i]?.map Prod.snd).getD []

structure Action where
  tool : Tool
  fields : Fields
  first : Path
  second : Option Path
  deriving Repr, DecidableEq

def Action.value (a : Action) : Bytes :=
  if a.tool = .rename then [] else arg a.fields 1

def destination (t : Tool) (fields : Fields) : Option (Option Path) :=
  if t = .rename then (resolve t (arg fields 1)).map some else some none

def prepare (f : Frame) : Option Action := do
  let t ← Tool.fromTag f.tag
  let parsed ← object f.body
  let fields ← arrange t parsed
  let first ← resolve t (arg fields 0)
  let second ← destination t fields
  return ⟨t,fields,first,second⟩

structure ValidAction (f : Frame) (a : Action) : Prop where
  tool : Tool.fromTag f.tag = some a.tool
  exactFields : ∃ parsed, object f.body = some parsed ∧ parsed.Perm a.fields ∧
    a.fields.map Prod.fst = keys a.tool ∧ (parsed.map Prod.fst).Nodup
  first : simplify (arg a.fields 0) = some a.first ∧ UnderWork a.tool a.first
  second : if a.tool = .rename then
    ∃ p, a.second = some p ∧ simplify (arg a.fields 1) = some p ∧ UnderWork .rename p
    else a.second = none

theorem prepare_safe {f : Frame} {a : Action} (ok : prepare f = some a) : ValidAction f a := by
  unfold prepare at ok
  obtain ⟨t, tag, tail₁⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨parsed, data, tail₂⟩ := Option.bind_eq_some_iff.mp tail₁
  obtain ⟨fields, ordered, tail₃⟩ := Option.bind_eq_some_iff.mp tail₂
  obtain ⟨p, path, tail₄⟩ := Option.bind_eq_some_iff.mp tail₃
  obtain ⟨dest, dst, last⟩ := Option.bind_eq_some_iff.mp tail₄
  change some (Action.mk t fields p dest) = some a at last
  cases last
  refine ⟨tag, ⟨parsed, data, schema ordered⟩, resolved path, ?_⟩
  simp only [destination] at dst
  change if t = .rename then ∃ x, dest = some x ∧ simplify (arg fields 1) = some x ∧ UnderWork .rename x
    else dest = none
  split
  · rename_i h
    subst t
    rw [ite_eq_left rfl] at dst
    obtain ⟨x, hx, eq⟩ := Option.map_eq_some_iff.mp dst
    exact ⟨x, eq.symm, resolved hx⟩
  · rename_i h
    rw [ite_eq_right h] at dst
    exact (Option.some.inj dst).symm

end JobChannel.Harness.Tools
