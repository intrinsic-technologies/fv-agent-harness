import Harness.Proofs.ServiceDecodeWhitelist

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
namespace JobChannel.HTTPS.Agent.ServiceElf.Decode.Projection
open _root_.JobChannel.Harness Fields
variable {tab : Table} {tree : Nat → Provider.Value} {i j k n stop : Nat}
  {f g : Index} {ms : List Member} {m : Member} {bs : Bytes}
  {name : String} {items out : List Item} {seen seen' : List Bytes}
  {vs : List Provider.Value}

theorem storeType (ok : reduce 1 f ms = some g) (mem : m ∈ ms)
    (eq : m.name = literal "store") : m.kind = 7 := by
  induction ms generalizing f with
  | nil => contradiction
  | cons v tail ih =>
    rw [reduce] at ok
    obtain ⟨a,ha,rest⟩ := Option.bind_eq_some_iff.mp ok
    rcases List.mem_cons.mp mem with rfl|mem
    · unfold Fields.advance Fields.select at ha
      rw [eq,show search key (literal "store") 20 0 = 20 by decide +kernel,
        ite_eq_left rfl,ite_eq_left rfl] at ha
      split at ha
      · next passed =>
        unfold Member.accepted at passed
        rw [eq,ite_eq_right (by decide : literal "store" ≠ literal "tools"),
          extraAllowed,show search metadata (literal "store") 25 0 = 2 by decide +kernel] at passed
        change (BitVec.twoPow 32 7).getLsbD _ = true at passed
        simp [BitVec.getLsbD_twoPow] at passed
        omega
      · contradiction
    · exact ih rest mem

theorem Object.store (h : Object tab tree 1 f ms) :
    Provider.optional (objectFields tree ms) "store" _root_.JobChannel.HTTPS.disabled = true := by
  unfold Provider.optional Provider.get
  by_cases mem : literal "store" ∈ ms.map Member.name
  · obtain ⟨m,hm,eq⟩ := List.mem_map.mp mem
    obtain ⟨lo,hi,tag⟩ := h.rows m hm
    rw [fieldLookup tree hm eq h.distinct,h.spec.disabled _ lo hi (tag.symm.trans (storeType h.done hm eq))]
    rfl
  · rw [lookupMissing tree mem]

theorem guarded {α : Type} {p : Prop} [Decidable p] {x : Option α} {a : α}
    (ok : (do guard p; x) = some a) : p ∧ x = some a := by
  by_cases hp : p <;> simp [guard,hp] at ok
  exact ⟨hp,ok⟩
  contradiction

theorem outer {model : Bytes} (d : TableModel tab tree) (ok : output tab model = some (j,seen)) :
    ∃ fs vs, tree 1 = .obj fs ∧ envelope fs model = true ∧ Provider.array fs "output" = some vs ∧
      tree j = .arr vs ∧ 0 < j ∧ j < tab.limit ∧ (tab.row j).kind = 2 ∧
      ArrayRows tab tree (tab.row j).next (j+1) vs := by
  unfold output at ok
  obtain ⟨idx,parsed,ok⟩ := Option.bind_eq_some_iff.mp ok
  have o := object d (by decide) d.root parsed
  obtain ⟨_,ok⟩ := guarded ok
  obtain ⟨status,ok⟩ := guarded ok
  obtain ⟨array,ok⟩ := guarded ok
  obtain ⟨error,ok⟩ := guarded ok
  obtain ⟨detail,ok⟩ := guarded ok
  obtain ⟨kind,ok⟩ := guarded ok
  obtain ⟨ids,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨modelOk,ok⟩ := guarded ok
  obtain ⟨_,ok⟩ := guarded ok
  obtain ⟨_,ok⟩ := guarded ok
  change some (idx.get 1,ids) = some (j,seen) at ok
  cases ok
  have complete := (o.read 0 "status" rfl (by decide) (by decide)).string status
  have list := o.read 1 "output" rfl (by decide) (by decide)
  obtain ⟨pos,vs,row,rows,lookup⟩ := list.arr array
  have noerr := (o.read 2 "error" rfl (by decide) (by decide)).optNull error
  have done := (o.read 3 "incomplete_details" rfl (by decide) (by decide)).optNull detail
  have root := (o.read 4 "object" rfl (by decide) (by decide)).optStr kind
  have chosen := (o.read 6 "model" rfl (by decide) (by decide)).optStr (bs := model)
    (modelOk.imp_right And.left)
  refine ⟨_,vs,o.shape,?_,?_,row,pos,list.bound,array,rows⟩
  · simp only [envelope,complete,BEq.rfl,chosen,noerr,done,root,o.store,Bool.and_self]
  · rw [Provider.array,lookup]

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Projection
