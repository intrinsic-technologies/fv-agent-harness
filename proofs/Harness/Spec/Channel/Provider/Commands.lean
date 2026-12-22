import Harness.Spec.Channel.Provider.Adapter

set_option autoImplicit false
namespace JobChannel.Provider
open _root_.JobChannel.Harness

variable {fs : Members} {c : Call} {out : List Value} {items : List Item} {v : Value}

structure Names (fields : Members) (call : Call) : Prop where
  kind : get fields "type" = some (.str (literal "function_call"))
  name : get fields "name" = some (.str (literal call.tool.name))
  id : get fields "call_id" = some (.str call.id)
  args : get fields "arguments" = some (.str call.args)

theorem exact_string {key : String} {b : Bytes} :
    string fs key = some b ↔ get fs key = some (.str b) := by
  unfold string
  cases get fs key with
  | none => simp
  | some v => cases v <;> simp

theorem exact_tool (tool : Tool) : byName (literal tool.name) = some tool := by
  cases tool <;> decide

theorem source :
    rawCall v = some c ↔ ∃ fs, v = .obj fs ∧ Names fs c := by
  constructor
  · intro ok
    cases v <;> try contradiction
    rename_i fields
    rw [rawCall] at ok
    split at ok <;> try contradiction
    rename_i kind
    obtain ⟨name,field,h⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨tool,named,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨id,which,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨args,data,eq⟩ := Option.bind_eq_some_iff.mp h
    cases eq
    unfold byName at named
    have ok := List.find?_some named
    have val : literal tool.name = name := eq_of_beq ok
    subst name
    exact ⟨fields,rfl,exact_string.mp kind,exact_string.mp field,
      exact_string.mp which,exact_string.mp data⟩
  · rintro ⟨fields,rfl,h⟩
    rw [rawCall,ite_eq_left (exact_string.mpr h.kind),fieldsOfCall]
    exact Option.bind_eq_some_iff.mpr ⟨_,exact_string.mpr h.name,
      Option.bind_eq_some_iff.mpr ⟨_,exact_tool _,
        Option.bind_eq_some_iff.mpr ⟨_,exact_string.mpr h.id,
          Option.bind_eq_some_iff.mpr ⟨_,exact_string.mpr h.args,rfl⟩⟩⟩⟩

private theorem no_commands (texts : List Bytes) :
    commands (texts.map Item.message) = [] := by
  induction texts with
  | nil => rfl
  | cons a rest ih => exact ih

theorem one (h : projectItem v = some items) :
    commands items = (rawCall v).toList := by
  cases v <;> try contradiction
  rename_i fields
  rw [projectItem,projectObject] at h
  rw [rawCall]
  split at h <;> try contradiction
  split at h
  · rename_i yes
    rw [ite_eq_left yes]
    split at h <;> try contradiction
    obtain ⟨cmd,ok,rfl⟩ := Option.map_eq_some_iff.mp h
    rw [ok]
    rfl
  · rename_i no
    rw [ite_eq_right no]
    split at h
    · obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨texts,_,eq⟩ := Option.bind_eq_some_iff.mp rest
      cases eq
      exact no_commands texts
    · split at h <;> try contradiction
      cases h
      rfl

theorem projection (h : project out = some items) :
    commands items = out.filterMap rawCall := by
  obtain ⟨groups,done,rfl⟩ := Option.map_eq_some_iff.mp h
  clear h
  induction out generalizing groups with
  | nil =>
    rw [List.mapM_nil] at done
    cases done
    rfl
  | cons x xs ih =>
    rw [List.mapM_cons] at done
    obtain ⟨ys,hx,rest⟩ := Option.bind_eq_some_iff.mp done
    obtain ⟨zs,hz,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    have split : commands (ys ++ zs.flatten) = commands ys ++ commands zs.flatten :=
      List.filterMap_append
    rw [List.flatten_cons,split,one hx,ih zs hz,List.filterMap_cons]
    cases rawCall x <;> rfl

theorem listed (h : project out = some items) :
    c ∈ commands items ↔ ∃ fs, Value.obj fs ∈ out ∧ Names fs c := by
  rw [projection h,List.mem_filterMap]
  constructor
  · rintro ⟨x,hx,eq⟩
    obtain ⟨fs,rfl,call⟩ := source.mp eq
    exact ⟨fs,hx,call⟩
  · rintro ⟨fs,m,fields⟩
    exact ⟨_,m,source.mpr ⟨_,rfl,fields⟩⟩

end JobChannel.Provider
