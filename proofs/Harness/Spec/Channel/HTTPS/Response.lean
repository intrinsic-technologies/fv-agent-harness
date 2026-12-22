import Harness.Spec.Channel.Provider.Response

/-! Response bodies on the authenticated HTTP side of slot 0. The service may
reject additional inputs, for example when its bounded JSON scratch space is
exhausted. -/
set_option autoImplicit false
namespace JobChannel.HTTPS
open _root_.JobChannel.Harness Provider

def disabled : Value → Bool
  | .flag false => true
  | _ => false

def envelope (fs : Members) (model : Bytes) : Bool :=
  string fs "status" == some (literal "completed") &&
  Provider.optional fs "model" (same model) && Provider.optional fs "error" isNull &&
  Provider.optional fs "incomplete_details" isNull && Provider.optional fs "object" (same (literal "response")) &&
  Provider.optional fs "store" disabled

def opaqueReasoning : Value → Bool
  | .obj fs => if string fs "type" = some (literal "reasoning") then
      (get fs "encrypted_content").any (label false) else true
  | _ => false

structure Answer where
  output : List Value
  items : List Item

def Answer.body (a : Answer) : Bytes := serialize a.items

def decode (model raw : Bytes) : Option Answer := do
  guard (fits (4 * replyMax) raw.length)
  let .obj fs ← document raw | none
  guard (envelope fs model)
  let vs ← Provider.array fs "output"
  guard (vs.all opaqueReasoning)
  let batch ← project vs
  if ValidBatch [] batch then some ⟨vs,batch⟩ else none

variable {model raw : Bytes} {fs : Members} {a : Answer}

theorem envelope_spec (ok : envelope fs model = true) :
    get fs "status" = some (.str (literal "completed")) ∧
    (∀ v, get fs "model" = some v → v = .str model) ∧
    (∀ v, get fs "error" = some v → v = .null) ∧
    (∀ v, get fs "incomplete_details" = some v → v = .null) ∧
    (∀ v, get fs "store" = some v → v = .flag false) := by
  simp only [envelope,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨status,selected⟩,err⟩,detail⟩,_⟩,store⟩ := ok
  refine ⟨exact_string.mp status,?_,?_,?_,?_⟩
  · intro v eq
    rw [Provider.optional,eq] at selected
    cases v <;> try contradiction
    simp [same] at selected
    exact congrArg Value.str selected
  · intro v eq
    rw [Provider.optional,eq] at err
    cases v <;> first | contradiction | rfl
  · intro v eq
    rw [Provider.optional,eq] at detail
    cases v <;> first | contradiction | rfl
  · intro v eq
    rw [Provider.optional,eq] at store
    cases v <;> try contradiction
    rename_i b
    cases b <;> first | contradiction | rfl

structure Accepted (model raw : Bytes) (a : Answer) : Prop where
  parsed : ∃ fields, Certificate model raw a.body fields a.output a.items ∧
    ∀ v, get fields "store" = some v → v = .flag false
  reasoning : ∀ fields, Value.obj fields ∈ a.output →
    string fields "type" = some (literal "reasoning") →
    ∃ data, get fields "encrypted_content" = some (.str data) ∧ data ≠ []

theorem decode_sound (ok : decode model raw = some a) : Accepted model raw a := by
  unfold decode at ok
  obtain ⟨_,size,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨tree,parsed,ok⟩ := Option.bind_eq_some_iff.mp ok
  cases tree <;> try contradiction
  rename_i fields
  obtain ⟨_,identity,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨vs,items,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,aside,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨batch,accepted,eq⟩ := Option.bind_eq_some_iff.mp ok
  split at eq <;> try contradiction
  rename_i valid
  cases eq
  simp [guard] at size identity aside
  obtain ⟨utf,tokens,distinct⟩ := document_sound parsed
  obtain ⟨completed,selected,err,details,store⟩ := envelope_spec identity
  refine ⟨⟨fields,⟨size,utf,tokens,distinct,completed,selected,err,details,
    array_exact items,accepted,valid,rfl,projection accepted⟩,store⟩,?_⟩
  intro f member kind
  have h := aside _ member
  simp only [opaqueReasoning,kind,ite_true] at h
  cases e : get f "encrypted_content" with
  | none => simp [e] at h
  | some v =>
    rw [e] at h
    cases v <;> try contradiction
    rename_i data
    refine ⟨data,rfl,?_⟩
    rintro rfl
    simp [label] at h

theorem Accepted.valid (ok : Accepted model raw a) : ValidBatch [] a.items := by
  obtain ⟨_,cert,_⟩ := ok.parsed
  exact cert.valid

theorem Accepted.origin (ok : Accepted model raw a) {c : Call} (issued : issuedBy c a.body) :
    ∃ fields, Value.obj fields ∈ a.output ∧ Names fields c := by
  obtain ⟨_,cert,_⟩ := ok.parsed
  exact cert.origin issued

end JobChannel.HTTPS
