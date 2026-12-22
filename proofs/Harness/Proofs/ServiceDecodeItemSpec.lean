import Harness.Proofs.ServiceDecodeCommand

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
namespace JobChannel.HTTPS.Agent.ServiceElf.Decode.Projection
open _root_.JobChannel.Harness Fields
variable {tab : Table} {tree : Nat → Provider.Value} {i j k n stop : Nat}
  {f g : Index} {ms : List Member} {m : Member} {bs : Bytes}
  {name : String} {items out : List Item} {seen seen' : List Bytes}
  {vs : List Provider.Value}

theorem messageItem (o : Object tab tree i f ms) (nested : i ≠ 1) (p : Acc items seen)
    (head : Provider.itemHeader (objectFields tree ms) = true)
    (type : Provider.string (objectFields tree ms) "type" = some (literal "message"))
    (bits : f.bits &&& 0xfffffdde = 0xc00)
    (role : (tab.row (f.get 10)).string = some (literal "assistant"))
    (body : Parts.parts tab true (literal "output_text") (f.get 11) items = some out) :
    Acc out seen ∧ Contributes (tree i) items out := by
  have assistant := (o.read 10 "role" rfl (by decide) (.inl nested)).string role
  have content := o.read 11 "content" rfl (by decide) (.inl nested)
  obtain ⟨acc,vs,xs,arr,non,map,eq⟩ := messageBody content p body
  rw [o.shape]
  refine ⟨acc,?_,_,?_,eq⟩
  · rw [opaqueReasoning,type,ite_eq_right (by decide)]
  · rw [Provider.projectItem,Provider.projectObject,ite_eq_right (by simp [head]),type,
        ite_eq_right (by decide),ite_eq_left rfl]
    simp only [o.messageNames nested bits,assistant,BEq.rfl,Bool.and_self,guard,ite_true,
      pure,Option.bind_eq_bind,Option.bind_some,arr,non,Bool.not_false,map]

theorem reasoningItem (o : Object tab tree i f ms) (nested : i ≠ 1)
    (head : Provider.itemHeader (objectFields tree ms) = true)
    (type : Provider.string (objectFields tree ms) "type" = some (literal "reasoning"))
    (bits : f.bits &&& 0xffffc5de = 0)
    (summary : Provider.optional (objectFields tree ms) "summary"
      (Provider.elementsAre (Provider.aside "summary_text")) = true)
    (content : Provider.optional (objectFields tree ms) "content"
      (Provider.elementsAre (Provider.aside "reasoning_text")) = true)
    (enc : Parts.textValid true (tab.row (f.get 13)).string = true) :
    Contributes (tree i) items items := by
  obtain ⟨ys,_,_,_,_,get,label⟩ := (o.read 13 "encrypted_content" rfl (by decide) (.inl nested)).label enc
  have good : Provider.label false (.str ys) = true := label
  have reasoning : Provider.reasoning (objectFields tree ms) = true := by
    rw [Provider.reasoning,o.reasonNames nested bits,summary,content,Provider.optional,get]
    simp only [Provider.isNull,good,Bool.false_or,Bool.and_self]
  rw [o.shape]
  refine ⟨?_,[],?_,(List.append_nil _).symm⟩
  · rw [opaqueReasoning,type,ite_eq_left rfl,get,Option.any_some,good]
  · rw [Provider.projectItem,Provider.projectObject,ite_eq_right (by simp [head]),type,
        ite_eq_right (by decide),ite_eq_right (by decide),ite_eq_left ⟨rfl,reasoning⟩]

theorem itemSpec (d : TableModel tab tree) (lo : 1 < i) (hi : i < tab.limit)
    (p : Acc items seen) (ok : item tab i seen items = some (seen',out)) :
    Acc out seen' ∧ Contributes (tree i) items out := by
  unfold item at ok
  obtain ⟨idx,parsed,ok⟩ := Option.bind_eq_some_iff.mp ok
  have o := object d (by omega) hi parsed
  have nested : i ≠ 1 := by omega
  obtain ⟨_,ok⟩ := guarded ok
  obtain ⟨status,ok⟩ := guarded ok
  obtain ⟨ids,remembered,ok⟩ := Option.bind_eq_some_iff.mp ok
  have acc := p.remembered remembered
  have id := (o.read 5 "id" rfl (by decide) (.inl nested)).identity remembered
  have complete := (o.read 0 "status" rfl (by decide) (.inl nested)).optStr status
  have head : Provider.itemHeader (objectFields tree (tab.row i).members) = true := by
    rw [Provider.itemHeader,complete,id]; rfl
  have type := o.read 9 "type" rfl (by decide) (.inl nested)
  dsimp only at ok
  split at ok
  · next e =>
    obtain ⟨bits,ok⟩ := guarded ok
    exact callItem o nested acc head (type.string e) bits ok
  split at ok
  · next e =>
    obtain ⟨bits,ok⟩ := guarded ok
    obtain ⟨role,ok⟩ := guarded ok
    obtain ⟨xs,body,ok⟩ := Option.bind_eq_some_iff.mp ok
    cases ok
    exact messageItem o nested acc head (type.string e) bits role body
  split at ok <;> try contradiction
  next e =>
    obtain ⟨bits,ok⟩ := guarded ok
    obtain ⟨a,first,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨b,second,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨enc,ok⟩ := guarded ok
    cases ok
    have s := o.read 12 "summary" rfl (by decide) (.inl nested)
    have c := o.read 11 "content" rfl (by decide) (.inl nested)
    obtain ⟨rfl,summary⟩ := asideBody s acc first
    obtain ⟨rfl,content⟩ := asideBody c acc second
    exact ⟨acc,reasoningItem o nested head (type.string e) bits summary content enc⟩

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Projection
