import Harness.Proofs.ServiceDecodeAccumulated

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
namespace JobChannel.HTTPS.Agent.ServiceElf.Decode.Projection
open _root_.JobChannel.Harness Fields
variable {tab : Table} {tree : Nat → Provider.Value} {i j k n stop : Nat}
  {f g : Index} {ms : List Member} {m : Member} {bs : Bytes}
  {name : String} {items out : List Item} {seen seen' : List Bytes}
  {vs : List Provider.Value}

variable {fs : Provider.Members} {mode : Bool} {kind : String}

theorem emptyRows (h : ArrayRows tab tree stop i vs) (atEnd : i = stop) : vs = [] := by
  cases h with
  | nil => rfl
  | cons step le _ => omega

theorem Field.listOptional (h : Field tab tree fs name j) (ok : Parts.emptyOptional tab j) :
    Provider.optional fs name (Provider.elementsAre Provider.isObject) = true := by
  rcases ok with z|⟨tag,e⟩
  · rw [Provider.optional,h.missing z]
  obtain ⟨_,vs,_,rows,get⟩ := h.arr tag
  rw [Provider.optional,get]
  rw [emptyRows rows e]; rfl

theorem Field.label (h : Field tab tree fs name j)
    (ok : Parts.textValid mode (tab.row j).string = true) :
    ∃ ys, (tab.row j).string = some ys ∧ text ys = true ∧ ys.length ≤ replyMax ∧
      (mode = true → ys ≠ []) ∧ Provider.get fs name = some (.str ys) ∧
      Provider.label (!mode) (.str ys) = true := by
  unfold Parts.textValid at ok
  split at ok
  · contradiction
  · next ys eq =>
    obtain ⟨get,txt,_⟩ := h.str eq
    obtain ⟨ne,size⟩ := of_decide_eq_true ok
    have non : mode = true → ys ≠ [] := by
      intro isTrue; exact ne.resolve_left (by simp [isTrue])
    refine ⟨ys,eq,txt,size,non,get,?_⟩
    have le : ys.length ≤ replyMax := size
    cases mode with
    | false => simp [Provider.label,le,txt]
    | true => simp [Provider.label,le,txt,non rfl]

def Content (mode : Bool) (kind : String) (vs : List Provider.Value)
    (items out : List Item) : Prop :=
  if mode then kind = "output_text" →
    ∃ xs, vs.mapM Provider.messageText = some xs ∧ out = items ++ xs.map Item.message
  else vs.all (Provider.aside kind) = true ∧ out = items

theorem partMeaning (d : TableModel tab tree) (lo : 1 < i) (hi : i < tab.limit)
    (p : Acc items seen) (ok : Parts.part tab mode (literal kind) i items = some out) :
    Acc out seen ∧ Content mode kind [tree i] items out := by
  unfold Parts.part at ok
  obtain ⟨idx,fields,ok⟩ := Option.bind_eq_some_iff.mp ok
  have o := object d (by omega) hi fields
  have nested : i ≠ 1 := by omega
  split at ok <;> try contradiction
  rename_i allowed
  split at ok <;> try contradiction
  rename_i type
  split at ok <;> try contradiction
  rename_i valid
  have typ := (o.read 9 "type" rfl (by decide) (.inl nested)).string type
  have txt := o.read 17 "text" rfl (by decide) (.inl nested)
  obtain ⟨ys,eq,textOk,size,non,lookup,label⟩ := txt.label valid
  cases mode with
  | false =>
    change some items = some out at ok
    cases ok
    refine ⟨p,?_⟩
    have label' : Provider.label true (.str ys) = true := label
    simp only [Content,o.shape,Bool.false_eq_true,ite_false,List.all_cons,List.all_nil,Provider.aside,
      o.asideNames nested allowed,typ,BEq.rfl,lookup,Option.any_some,label',Bool.and_self,and_self]
  | true =>
    simp only [Parts.projectText,ite_true,eq,Option.getD_some] at ok
    split at ok <;> try contradiction
    rename_i annotations
    split at ok <;> try contradiction
    rename_i logprobs
    split at ok <;> try contradiction
    rename_i fit
    cases ok
    have a := (o.read 18 "annotations" rfl (by decide) (.inl nested)).listOptional annotations
    have l := (o.read 19 "logprobs" rfl (by decide) (.inl nested)).listOptional logprobs
    refine ⟨p.message fit (non rfl) size textOk,?_⟩
    rw [Content,ite_eq_left rfl]
    rintro rfl
    have projected : Provider.messageText (tree i) = some ys := by
      rw [o.shape,Provider.messageText]
      simp only [o.outputNames nested allowed,typ,BEq.rfl,a,l,Bool.and_self,ite_true,txt.string eq]
    refine ⟨[ys],?_,rfl⟩
    rw [List.mapM_cons,projected]; rfl

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Projection
