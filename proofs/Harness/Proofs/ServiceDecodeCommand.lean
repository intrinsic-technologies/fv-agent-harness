import Harness.Proofs.ServiceDecodeContents

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
namespace JobChannel.HTTPS.Agent.ServiceElf.Decode.Projection
open _root_.JobChannel.Harness Fields
variable {tab : Table} {tree : Nat → Provider.Value} {i j k n stop : Nat}
  {f g : Index} {ms : List Member} {m : Member} {bs : Bytes}
  {name : String} {items out : List Item} {seen seen' : List Bytes}
  {vs : List Provider.Value}

variable {fs : Provider.Members}

theorem Field.identity (h : Field tab tree fs name j) (ok : remember tab j seen = some seen') :
    Provider.optional fs name (Provider.label false) = true := by
  by_cases z : j = 0
  · rw [Provider.optional,h.missing z]
  rw [remember,ite_eq_right z] at ok
  split at ok <;> try contradiction
  next xs eq =>
    split at ok <;> try contradiction
    next good =>
      have len : xs.length ≤ replyMax := good.2.1
      obtain ⟨lookup,txt,_⟩ := h.str eq
      rw [Provider.optional,lookup]; simp [Provider.label,len,good.1,txt]

theorem callFields (o : Object tab tree i f ms) (nested : i ≠ 1) (p : Acc items seen)
    (ok : call tab f seen items = some (seen',out)) :
    Acc out seen' ∧ ∃ c, Provider.fieldsOfCall (objectFields tree ms) = some c ∧
      out = items ++ [.call c] := by
  unfold call at ok
  obtain ⟨id,ident,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨idLen,ok⟩ := guarded ok
  obtain ⟨args,arg,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨argLen,ok⟩ := guarded ok
  obtain ⟨ascii,ok⟩ := guarded ok
  obtain ⟨nextSeen,remembered,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨toolName,nameEq,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨tool,lookup,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨bounds,ok⟩ := guarded ok
  cases ok
  have fid := o.read 14 "call_id" rfl (by decide) (.inl nested)
  have fname := o.read 15 "name" rfl (by decide) (.inl nested)
  have farg := o.read 16 "arguments" rfl (by decide) (.inl nested)
  have idSize : fits idMax id.length := ⟨List.length_pos_iff.mpr idLen.1,idLen.2⟩
  have argSize : fits argsMax args.length := ⟨List.length_pos_iff.mpr argLen.1,argLen.2⟩
  let c : Call := ⟨tool,id,args⟩
  have valid : c.valid = true := by
    simp only [c,Call.valid,decide_eq_true idSize,decide_eq_true argSize,
      (farg.str arg).2.1,ascii,Bool.and_self]
  refine ⟨p.call (fid.str ident).2.2 ident valid remembered bounds.1 bounds.2,c,?_,rfl⟩
  simp only [Provider.fieldsOfCall,fname.string nameEq,Option.bind_eq_bind,Option.bind_some,
    lookup,fid.string ident,farg.string arg]
  rfl

def Contributes (v : Provider.Value) (items out : List Item) : Prop :=
  opaqueReasoning v = true ∧ ∃ group, Provider.projectItem v = some group ∧ out = items ++ group

theorem callItem (o : Object tab tree i f ms) (nested : i ≠ 1) (p : Acc items seen)
    (head : Provider.itemHeader (objectFields tree ms) = true)
    (type : Provider.string (objectFields tree ms) "type" = some (literal "function_call"))
    (bits : f.bits &&& 0xfffffdde = 0x1c000)
    (ok : call tab f seen items = some (seen',out)) :
    Acc out seen' ∧ Contributes (tree i) items out := by
  obtain ⟨acc,c,get,eq⟩ := callFields o nested p ok
  rw [o.shape]
  refine ⟨acc,?_,[.call c],?_,eq⟩
  · rw [opaqueReasoning,type,ite_eq_right (by decide)]
  · rw [Provider.projectItem,Provider.projectObject]
    simp only [head,Bool.not_true,Bool.false_eq_true,ite_false,type,ite_true,
      o.callNames nested bits,get,Option.map_some]

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Projection
