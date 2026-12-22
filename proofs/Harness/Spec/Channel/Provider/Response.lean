import Harness.Spec.Channel.Provider.Commands
import Harness.Spec.Channel.Harness.Composition

set_option autoImplicit false
namespace JobChannel.Provider
open _root_.JobChannel.Harness

variable {model raw body : Bytes} {batch : List Item} {out : List Value}
  {fs : Members} {call : Call}

theorem array_exact {name : String} (h : array fs name = some out) :
    get fs name = some (.arr out) := by
  unfold array at h
  split at h <;> try contradiction
  cases h
  assumption

theorem header_spec (ok : header fs model = true) :
    get fs "status" = some (.str (literal "completed")) ∧
    (∀ v, get fs "model" = some v → v = .str model) ∧
    (∀ v, get fs "error" = some v → v = .null) ∧
    (∀ v, get fs "incomplete_details" = some v → v = .null) := by
  simp only [header,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨_,status⟩,err⟩,detail⟩,_⟩,_⟩,_⟩,id⟩,_⟩ := ok
  refine ⟨exact_string.mp status,?_,?_,?_⟩
  · intro v h
    rw [optional,h] at id
    cases v <;> simp [same] at id
    exact congrArg _ id.1
  · intro v h
    rw [optional,h] at err
    cases v <;> first | contradiction | rfl
  · intro v h
    rw [optional,h] at detail
    cases v <;> first | contradiction | rfl

structure Certificate (model raw body : Bytes) (fs : Members) (out : List Value)
    (batch : List Item) : Prop where
  bound : fits (4*replyMax) raw.length
  utf8 : text raw = true
  scanned : Reads raw.length raw (Value.obj fs).render
  distinct : (Value.obj fs).checked = true
  status : get fs "status" = some (.str (literal "completed"))
  selection : ∀ v, get fs "model" = some v → v = .str model
  noError : ∀ v, get fs "error" = some v → v = .null
  complete : ∀ v, get fs "incomplete_details" = some v → v = .null
  output : get fs "output" = some (.arr out)
  allItems : project out = some batch
  valid : ValidBatch [] batch
  exact : body = serialize batch
  order : commands batch = out.filterMap rawCall

theorem certified (h : normalize model raw = some body) :
    ∃ fs out batch, Certificate model raw body fs out batch := by
  unfold normalize at h
  obtain ⟨_,size,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨tree,parsed,h⟩ := Option.bind_eq_some_iff.mp h
  cases tree <;> try contradiction
  rename_i fields
  obtain ⟨_,identity,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨vs,items,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨batch,accepted,eq⟩ := Option.bind_eq_some_iff.mp h
  split at eq <;> try contradiction
  rename_i valid
  cases eq
  simp [guard] at size identity
  obtain ⟨text,tokens,distinct⟩ := document_sound parsed
  obtain ⟨completed,selected,err,details⟩ := header_spec identity
  exact ⟨fields,vs,batch,size,text,tokens,distinct,completed,selected,err,details,
    array_exact items,accepted,valid,rfl,projection accepted⟩

theorem Certificate.origin (ok : Certificate model raw body fs out batch)
    (issued : issuedBy call body) :
    ∃ fields, Value.obj fields ∈ out ∧ Names fields call := by
  obtain ⟨xs,seen,valid,eq,member⟩ := issued
  have fromBatch := validate_complete ok.valid
  have fromSeen : ValidBatch [] xs := by
    refine ⟨valid.1,valid.2.1,?_,valid.2.2.2⟩
    exact (List.nodup_append.mp valid.2.2.1).2.1
  rw [←ok.exact,eq,validate_complete fromSeen] at fromBatch
  exact (listed ok.allItems).mp ((Option.some.inj fromBatch) ▸ member)

end JobChannel.Provider
