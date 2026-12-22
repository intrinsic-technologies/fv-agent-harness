import Harness.Proofs.ToolsArgsImage
import Harness.Proofs.Controller.UtfState
import Harness.Proofs.ToolsStringPath

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

namespace JobChannel.HTTPS.Agent.ToolsArgs
local notation "Cursor" => ToolsTrace.Cursor
local notation "LocalPath" => ToolsTrace.LocalPath
local notation "Pushed" => ToolsTrace.Pushed
local notation "PutBlock" => ToolsTrace.PutBlock
open _root_.JobChannel.Harness _root_.JobChannel.Harness.Tools JobChannel.Controller.UTF8

def tailsOK (x : UInt8) : Bytes → Bool
  | [] => false
  | y :: ys =>
    decide (0xc2 ≤ x.toNat ∧ x.toNat ≤ 0xf4 ∧ (y :: ys).length = widthAfter x ∧
      (∀ z ∈ y :: ys, 0x80 ≤ z.toNat ∧ z.toNat < 0xc0) ∧
      (x.toNat = 0xe0 → 0xa0 ≤ y.toNat) ∧ (x.toNat = 0xed → y.toNat < 0xa0) ∧
      (x.toNat = 0xf0 → 0x90 ≤ y.toNat) ∧ (x.toNat = 0xf4 → y.toNat < 0x90))

theorem tailsOK_iff (x y : UInt8) (ys : Bytes) : tailsOK x (y :: ys) = true ↔ Scalar x y ys := by
  rw [tailsOK,decide_eq_true_eq]
  constructor
  · rintro ⟨a,b,c,d,e,f,g,h⟩
    exact ⟨a,b,c,d,e,f,g,h⟩
  · intro h
    exact ⟨h.low,h.high,h.count,h.checked,h.shortest3,h.scalar3,h.shortest4,h.scalar4⟩

def textLoop : Nat → Bytes → Bool
  | _, [] => true
  | 0, _ :: _ => false
  | n+1, x :: xs =>
    if x.toNat < 128 then x != 0 && textLoop n xs
    else tailsOK x (xs.take (widthAfter x)) && textLoop n (xs.drop (widthAfter x))

theorem textLoop_sound {fuel : Nat} {raw : Bytes} (ok : textLoop fuel raw = true) : Units raw := by
  induction fuel generalizing raw with
  | zero => cases raw with
    | nil => exact .nil
    | cons => contradiction
  | succ n ih =>
    cases raw with
    | nil => exact .nil
    | cons x xs =>
      rw [textLoop] at ok
      split at ok
      · rename_i small
        simp only [Bool.and_eq_true,bne_iff_ne] at ok
        exact .ascii ok.1 small (ih ok.2)
      · obtain ⟨a,b⟩ := Bool.and_eq_true _ _ |>.mp ok
        have split := List.take_append_drop (widthAfter x) xs
        cases eq : xs.take (widthAfter x) with
        | nil => rw [eq] at a; contradiction
        | cons y ys =>
          rw [eq] at a split
          exact congrArg (List.cons x) split ▸
            (Units.more ((tailsOK_iff ..).mp a) (ih b))

theorem textLoop_complete {raw : Bytes} (ok : Units raw) {fuel : Nat} (le : raw.length ≤ fuel) :
    textLoop fuel raw = true := by
  induction ok generalizing fuel with
  | nil => cases fuel <;> rfl
  | ascii lo hi _ ih =>
    cases fuel with
    | zero => simp at le
    | succ n =>
      rw [textLoop,ite_eq_left hi]
      simp [lo,ih (by simpa using le : _ ≤ n)]
  | more h _ ih =>
    cases fuel with
    | zero => simp at le
    | succ n =>
      rw [textLoop,ite_eq_right (by have := h.low; omega),← h.count,
        List.take_left,List.drop_left,Bool.and_eq_true]
      exact ⟨(tailsOK_iff ..).mpr h,ih (by simp only [List.length_cons,List.length_append] at le; omega)⟩

def checkText (raw : Bytes) := textLoop raw.length raw

theorem checkText_eq (raw : Bytes) : checkText raw = text raw := by
  apply Bool.eq_iff_iff.mpr
  rw [text_iff]
  exact ⟨textLoop_sound,fun h => textLoop_complete h (Nat.le_refl _)⟩

theorem length_guard (n : BitVec 32) :
    (n - 0x10001).toNat < 0xffff0000 ↔ n.toNat = 0 ∨ argsMax < n.toNat := by
  rw [BitVec.toNat_sub,show (0x10001 : BitVec 32).toNat = 65537 by rfl]
  unfold argsMax
  have := n.isLt
  omega

def readField (s : Bytes) : Option ((Bytes × Bytes) × Bytes) := do
  let (key,58 :: rest) ← (string s).result | none
  let (value,tail) ← (string rest).result
  return ((key,value),tail)

theorem readField_eq : readField = field := by
  funext s
  simp only [readField,string_eq,field]
  rfl

def scanObject (raw : Bytes) : Option Fields := do
  if raw.isEmpty || raw.length > 65536 || !checkText raw then none else
  let 123 :: s := space raw | none
  let (a,tail) ← readField s
  match tail with
  | 125 :: rest => if (space rest).isEmpty then some [a] else none
  | 44 :: rest =>
    let (b,125 :: last) ← readField rest | none
    if (space last).isEmpty then some [a,b] else none
  | _ => none

theorem scanObject_eq (raw : Bytes) : scanObject raw = object raw := by
  cases raw with
  | nil => rfl
  | cons b xs =>
    simp only [scanObject,object,argsMax,readField_eq,space_eq,checkText_eq,
      List.isEmpty_cons,Bool.false_or]
    rw [Bool.or_comm]
    rfl

def schemaFor (t : Tool) : List Bytes :=
  if t.tag = 5 then [literal "from",literal "to"]
  else if t.tag = 2 then [literal "path",literal "content"]
  else if t.tag = 4 then [literal "path",literal "mode"]
  else [literal "path"]

theorem schemaFor_eq : schemaFor = keys := by funext t; cases t <;> rfl

def assign : List Bytes → Fields → Option Fields
  | [k], [a] => if a.1 = k then some [a] else none
  | [k,l], [a,b] =>
    if a.1 = k ∧ b.1 = l then some [a,b]
    else if a.1 = l ∧ b.1 = k then some [b,a] else none
  | _, _ => none

theorem assign_eq (t : Tool) (xs : Fields) : assign (schemaFor t) xs = arrange t xs := by
  rw [schemaFor_eq,arrange]
  have shape : (∃ k, keys t = [k]) ∨ (∃ k l, keys t = [k,l]) := by
    cases t <;> simp [keys]
  rcases shape with ⟨k,h⟩ | ⟨k,l,h⟩
  · rw [h]
    match xs with
    | [] | [_] | [_,_] => simp [assign]
    | a :: b :: c :: rest =>
      have bad : (a :: b :: c :: rest).reverse.map Prod.fst ≠ [k] := by
        intro eq
        have := congrArg List.length eq
        simp at this
      rw [ite_eq_right (by simp),ite_eq_right bad]
      rfl
  · rw [h]
    match xs with
    | [] | [_] => simp [assign]
    | [a,b] => simp [assign,and_comm]
    | a :: b :: c :: rest =>
      have bad : (a :: b :: c :: rest).reverse.map Prod.fst ≠ [k,l] := by
        intro eq
        have := congrArg List.length eq
        simp at this
      rw [ite_eq_right (by simp),ite_eq_right bad]
      rfl

def toolArgs (f : Frame) : Option Action := do
  if f.tag ≥ 7 then none else
  let t ← Tool.fromTag f.tag
  let raw ← scanObject f.body
  let fields ← assign (schemaFor t) raw
  let first ← path (t == .listDir) (arg fields 0)
  let second ← (if t = .rename then (path (t == .listDir) (arg fields 1)).map some else some none)
  return ⟨t,fields,first,second⟩

theorem decode_tag_eq {tag : UInt8} {t : Tool} (h : Tool.fromTag tag = some t) :
    tag = t.tag := by
  unfold Tool.fromTag at h
  split at h <;> cases h <;> rfl

theorem toolArgs_model_matches_prepare (f : Frame) : toolArgs f = prepare f := by
  rw [toolArgs,prepare]
  split
  · rename_i bad
    have h : Tool.fromTag f.tag = none := by
      cases e : Tool.fromTag f.tag with
      | none => rfl
      | some t =>
        rw [decode_tag_eq e] at bad
        exact False.elim (Nat.not_le_of_gt (Tool.tag_lt t) bad)
    rw [h]
    rfl
  · simp only [scanObject_eq,assign_eq,path_eq,destination]

theorem toolArgs_reject {f : Frame}
    (bad : f.tag ≥ 7 ∨ f.body = [] ∨ argsMax < f.body.length ∨ text f.body = false) :
    toolArgs f = none := by
  rcases bad with tag | empty | big | invalid
  · rw [toolArgs,ite_eq_left tag]
  all_goals
    rw [toolArgs_model_matches_prepare,prepare]
    have h : object f.body = none := by
      first | (rw [empty]; rfl) | simp [object, *]
    cases Tool.fromTag f.tag <;> simp [h]

private theorem short_perm {xs ys : Fields} (perm : xs.Perm ys) (short : ys.length ≤ 2) :
    xs = ys ∨ xs.reverse = ys := by
  match ys with
  | [] => exact .inl perm.eq_nil
  | [_] => exact .inl perm.eq_singleton
  | [a,b] =>
    have len := perm.length_eq
    match xs with
    | [] => contradiction
    | x :: tail =>
      have mem : x ∈ [a,b] := perm.mem_iff.mp List.mem_cons_self
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl | rfl
      · rw [perm.cons_inv.eq_singleton]
        exact .inl rfl
      · have rev : (x :: tail).Perm [x,a] := perm.trans (List.Perm.swap ..)
        rw [rev.cons_inv.eq_singleton]
        exact .inr rfl
  | _ :: _ :: _ :: _ => simp at short

theorem arrange_of_valid {t : Tool} {xs ys : Fields} (perm : xs.Perm ys)
    (named : ys.map Prod.fst = keys t) : arrange t xs = some ys := by
  have short : ys.length ≤ 2 := by
    rw [← List.length_map (f := Prod.fst),named]
    cases t <;> decide
  rcases short_perm perm short with e | e
  · rw [e,arrange,ite_eq_left named]
  · subst ys
    have shape : (∃ k, keys t = [k]) ∨ (∃ k l, keys t = [k,l] ∧ k ≠ l) := by
      cases t <;> first | exact .inl ⟨_,rfl⟩ | exact .inr ⟨_,_,rfl,by decide⟩
    rw [arrange,ite_eq_left named]
    split
    · rename_i order
      have same := order.trans named.symm
      match xs with
      | [] | [_] => rfl
      | [a,b] =>
        have ne : a.1 ≠ b.1 := by
          rcases shape with ⟨_,h⟩ | ⟨k,l,h,n⟩
          · simp [h] at order
          · simp [h] at order
            exact order.1.symm ▸ order.2.symm ▸ n
        simp [ne] at same
      | _ :: _ :: _ :: _ => simp at short
    · rfl

theorem toolArgs_iff_valid {f : Frame} {a : Action} :
    toolArgs f = some a ↔ ValidAction f a := by
  rw [toolArgs_model_matches_prepare]
  refine ⟨prepare_safe,?_⟩
  intro valid
  obtain ⟨parsed,raw,perm,named,_⟩ := valid.exactFields
  have ordered := arrange_of_valid perm named
  have first : resolve a.tool (arg a.fields 0) = some a.first := by
    rw [resolve,valid.first.1,Option.bind_some,ite_eq_left valid.first.2]
  have second : destination a.tool a.fields = some a.second := by
    have cond := valid.second
    unfold destination
    split
    · rename_i ren
      rw [ite_eq_left ren] at cond
      obtain ⟨p,eq,sim,under⟩ := cond
      rw [resolve,sim,Option.bind_some,ren,ite_eq_left under,eq,Option.map_some]
    · rename_i other
      rw [ite_eq_right other] at cond
      rw [cond]
  simp only [prepare,valid.tool,raw,ordered,first,second,bind,Option.bind_some]
  rfl

structure Buffers where
  first : Bytes
  second : Bytes
  value : Bytes
  deriving DecidableEq, Repr

def outputs (a : Action) : Buffers :=
  ⟨a.first.bytes ++ [0], (a.second.map Path.bytes).getD [] ++ [0], a.value ++ [0]⟩

theorem toolArgs_model_work_confined {f : Frame} {a : Action} (ok : toolArgs f = some a) :
    Canonical (f.tag == 0) (outputs a).first ∧
    (f.tag = 5 → Canonical false (outputs a).second) ∧
    (f.tag ≠ 5 → (outputs a).second = [0]) := by
  have valid := toolArgs_iff_valid.mp ok
  rw [decode_tag_eq valid.tool]
  have root : (a.tool.tag == 0) = (a.tool == .listDir) := by cases a.tool <;> rfl
  have ren : a.tool.tag = 5 ↔ a.tool = .rename := by cases a.tool <;> decide
  rw [root]
  refine ⟨canonical_buffer valid.first.2,?_,?_⟩
  · intro h
    have dst := valid.second
    rw [ite_eq_left (ren.mp h)] at dst
    obtain ⟨p,eq,_,under⟩ := dst
    rw [outputs,eq]
    exact canonical_buffer under
  · intro h
    have dst := valid.second
    rw [ite_eq_right (mt ren.mpr h)] at dst
    rw [outputs,dst]
    rfl

theorem outputs_exact {f : Frame} {b : Buffers} :
    (toolArgs f).map outputs = some b ↔ ∃ a, ValidAction f a ∧ outputs a = b := by
  simp only [Option.map_eq_some_iff,toolArgs_iff_valid]

theorem readField_safe {xs key val tail : Bytes} (valid : text xs = true)
    (ok : readField xs = some ((key,val),tail)) :
    text key = true ∧ text val = true ∧ text tail = true ∧
    key.length + val.length + tail.length + 3 ≤ xs.length := by
  unfold readField at ok
  obtain ⟨⟨k,rest⟩,hk,run⟩ := Option.bind_eq_some_iff.mp ok
  dsimp only at run
  split at run
  · obtain ⟨⟨v,t⟩,hv,eq⟩ := Option.bind_eq_some_iff.mp run
    rename_i patternEq
    cases patternEq
    cases eq
    obtain ⟨vk,vr⟩ := string_utf8 valid hk
    obtain ⟨vv,vt⟩ := string_utf8 (tail_utf8 vr (by decide)) hv
    have a := (string_success hk).2.2
    have b := (string_success hv).2.2
    simp only [List.length_cons] at a
    exact ⟨vk,vv,vt,by dsimp only; omega⟩
  · contradiction

def FieldFits (a : Bytes × Bytes) : Prop :=
  text a.1 = true ∧ text a.2 = true ∧ a.1.length + a.2.length < argsMax

theorem scanObject_safe {xs : Bytes} {fs : Fields} (ok : scanObject xs = some fs) :
    ∀ a ∈ fs, FieldFits a := by
  unfold scanObject at ok
  split at ok
  · contradiction
  rename_i allow
  simp only [Bool.or_eq_true, Bool.not_eq_true', checkText_eq, decide_eq_true_eq,
    not_or, Bool.not_eq_false] at allow
  have good := space_utf8 allow.2
  have bound := space_length xs
  split at ok
  · rename_i rest he
    rw [he] at good bound
    obtain ⟨⟨⟨k,v⟩,tail⟩,ha,run⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨vk,vv,vt,sz⟩ := readField_safe (tail_utf8 good (by decide)) ha
    rw [List.length_cons] at bound
    have fits : FieldFits (k,v) := ⟨vk,vv,by dsimp only [argsMax]; omega⟩
    dsimp only at run
    split at run
    · split at run
      · cases run
        simpa using fits
      · contradiction
    · obtain ⟨⟨⟨k',v'⟩,tail'⟩,hb,run⟩ := Option.bind_eq_some_iff.mp run
      obtain ⟨vk',vv',_,sz'⟩ := readField_safe (tail_utf8 vt (by decide)) hb
      rw [List.length_cons] at sz
      have fits' : FieldFits (k',v') := ⟨vk',vv',by dsimp only [argsMax]; omega⟩
      split at run
      · rename_i pairEq
        cases pairEq
        split at run
        · cases run; simp [fits,fits']
        · contradiction
      · contradiction
    · contradiction
  · contradiction

theorem toolArgs_fields_fit {f : Frame} {a : Action} (ok : toolArgs f = some a) :
    ∀ x ∈ a.fields, FieldFits x := by
  obtain ⟨fs,h,perm,_⟩ := (toolArgs_iff_valid.mp ok).exactFields
  rw [← scanObject_eq] at h
  exact fun x mem => scanObject_safe h x (perm.mem_iff.mpr mem)

theorem toolArgs_value_safe {f : Frame} {a : Action} (ok : toolArgs f = some a) :
    (outputs a).value = a.value ++ [0] ∧ 0 ∉ a.value ∧ text a.value = true ∧
      (outputs a).value.length ≤ argsMax + 1 := by
  have clean : text a.value = true ∧ a.value.length ≤ argsMax := by
    unfold Action.value arg
    split
    · exact ⟨rfl,Nat.zero_le _⟩
    · cases eq : a.fields[1]? with
      | none => exact ⟨rfl,Nat.zero_le _⟩
      | some x =>
        obtain ⟨_,ht,hl⟩ := toolArgs_fields_fit ok x (List.mem_of_getElem? eq)
        exact ⟨ht,show x.2.length ≤ argsMax by omega⟩
  have nz := clean.1
  simp [text] at nz
  refine ⟨rfl,nz.1,clean.1,?_⟩
  simpa [outputs] using clean.2

def toolArgsBuffers (f : Frame) : Option Buffers := do
  if f.tag ≥ 7 then none else
  let t ← Tool.fromTag f.tag
  let fields ← scanObject f.body
  let ordered ← assign (schemaFor t) fields
  let first ← pathBytes (f.tag == 0) (arg ordered 0)
  if f.tag = 5 then
    let second ← pathBytes false (arg ordered 1)
    return ⟨first,second,[0]⟩
  else return ⟨first,[0],arg ordered 1 ++ [0]⟩

private theorem orderedArg_text {t : Tool} {raw : Bytes} {fields ordered : Fields}
    (parsed : scanObject raw = some fields) (order : assign (schemaFor t) fields = some ordered)
    (n : Nat) : text (arg ordered n) = true := by
  rw [assign_eq] at order
  unfold arg
  cases e : ordered[n]? with
  | none => rfl
  | some kv =>
    have mem := (schema order).1.mem_iff.mpr (List.mem_of_getElem? e)
    exact (scanObject_safe parsed kv mem).2.1

theorem toolArgsBuffers_eq (f : Frame) : toolArgsBuffers f = (prepare f).map outputs := by
  rw [← toolArgs_model_matches_prepare,toolArgsBuffers,toolArgs]
  split
  · rfl
  cases tag : Tool.fromTag f.tag with
  | none => rfl
  | some t =>
    simp only [bind,Option.bind_some]
    cases parsed : scanObject f.body with
    | none => rfl
    | some fields =>
      simp only [Option.bind_some]
      cases order : assign (schemaFor t) fields with
      | none => rfl
      | some ordered =>
        have one := orderedArg_text parsed order 0
        have two := orderedArg_text parsed order 1
        simp only [Option.bind_some,decode_tag_eq tag,pathBytes_eq one,pathBytes_eq two]
        have root : (t.tag == 0) = (t == .listDir) := by cases t <;> rfl
        have rename : t.tag = 5 ↔ t = .rename := by cases t <;> decide
        rw [root]
        cases path (t == .listDir) (arg ordered 0) with
        | none => rfl
        | some p =>
          by_cases ren : t = .rename
          · subst t
            simp only [Tool.tag,ite_true,Option.map_some,Option.bind_some]
            rw [show (Tool.rename == Tool.listDir) = false by rfl]
            cases path false (arg ordered 1) <;> rfl
          · simp only [ite_eq_right (mt rename.mp ren),ite_eq_right ren,
              Option.map_some,Option.bind_some,pure,outputs,Action.value]
            rfl

theorem toolArgsBuffers_valid {f : Frame} {b : Buffers} :
    toolArgsBuffers f = some b ↔ ∃ a, ValidAction f a ∧ outputs a = b := by
  rw [toolArgsBuffers_eq,← toolArgs_model_matches_prepare,outputs_exact]

theorem toolArgsBuffers_confined {f : Frame} {b : Buffers} (ok : toolArgsBuffers f = some b) :
    Canonical (f.tag == 0) b.first ∧ (f.tag = 5 → Canonical false b.second) ∧
    (f.tag ≠ 5 → b.second = [0]) ∧
    ∃ val, b.value = val ++ [0] ∧ 0 ∉ val ∧ text val = true ∧ b.value.length ≤ argsMax + 1 := by
  obtain ⟨a,ha,rfl⟩ := toolArgsBuffers_valid.mp ok
  have accepted := toolArgs_iff_valid.mpr ha
  obtain ⟨first,second,other⟩ := toolArgs_model_work_confined accepted
  exact ⟨first,second,other,a.value,toolArgs_value_safe accepted⟩

abbrev Mask := BitVec 32
def slotBit (second : Bool) : Mask := if second then 2 else 1
def wanted (tool : Tool) : Mask := if tool.tag = 2 ∨ tool.tag = 4 ∨ tool.tag = 5 then 3 else 1
def primary (tool : Tool) : Bytes := if tool.tag = 5 then literal "from" else literal "path"
def secondary (tool : Tool) : Option Bytes :=
  if tool.tag = 2 then some (literal "content")
  else if tool.tag = 4 then some (literal "mode")
  else if tool.tag = 5 then some (literal "to")
  else none

def classifyKey (tool : Tool) (key : Bytes) : Option Bool :=
  if key = primary tool then some false
  else if secondary tool = some key then some true else none

def blank : Buffers := ⟨[0],[0],[0]⟩

def putPath (o : Buffers) (second : Bool) (dest : Bytes) : Buffers :=
  if second then {o with second := dest} else {o with first := dest}

def storeValue (tool : Tool) (o : Buffers) (second : Bool) (v : Bytes) : Option Buffers :=
  if second && tool.tag != 5 then some {o with value := v ++ [0]}
  else (pathBytes (tool.tag == 0) v).map (putPath o second)

def markField (tool : Tool) (seen : Mask) (o : Buffers) (a : Bytes × Bytes) : Option (Mask × Buffers) := do
  let second ← classifyKey tool a.1
  if (slotBit second &&& seen) ≠ 0 then none else
  let next ← storeValue tool o second a.2
  return (slotBit second ||| seen,next)

def marked (tool : Tool) (fs : Fields) : Option Buffers := do
  let (mask,out) ← fs.foldlM (fun st => markField tool st.1 st.2) (0,blank)
  if mask = wanted tool then some out else none

def orderedBuffers (tool : Tool) (fs : Fields) : Option Buffers := do
  let ordered ← assign (schemaFor tool) fs
  let first ← pathBytes (tool.tag == 0) (arg ordered 0)
  if tool.tag = 5 then
    let second ← pathBytes false (arg ordered 1)
    return ⟨first,second,[0]⟩
  else return ⟨first,[0],arg ordered 1 ++ [0]⟩

private theorem keySchema (tool : Tool) :
    (secondary tool = none ∧ schemaFor tool = [primary tool] ∧ wanted tool = 1 ∧ tool.tag ≠ 5) ∨
    (∃ k, secondary tool = some k ∧ schemaFor tool = [primary tool,k] ∧
      wanted tool = 3 ∧ k ≠ primary tool ∧ (tool.tag == 0) = false) := by
  cases tool
  all_goals first | exact .inl ⟨rfl,rfl,rfl,by decide⟩ | exact .inr ⟨_,rfl,rfl,rfl,by decide,rfl⟩

private theorem markedOne (tool : Tool) (a : Bytes × Bytes) :
    marked tool [a] = orderedBuffers tool [a] := by
  rcases keySchema tool with ⟨no,schema,want,notRen⟩ | ⟨k,extra,schema,want,_,_⟩
  · simp only [marked,List.foldlM_cons,List.foldlM_nil,markField,classifyKey,no,orderedBuffers,schema,
      assign,want,ite_eq_right notRen]
    by_cases key : a.1 = primary tool
    · rw [ite_eq_left key,ite_eq_left key]
      cases hp : pathBytes (tool.tag == 0) a.2 <;> simp [slotBit,storeValue,arg,hp,putPath,blank]
    · simp [key]
  · simp only [marked,List.foldlM_cons,List.foldlM_nil,markField,classifyKey,extra,orderedBuffers,
      schema,assign,want]
    split
    · cases hp : storeValue tool blank false a.2 <;> simp [hp,slotBit]
    · split
      · cases hp : storeValue tool blank true a.2 <;> simp [hp,slotBit]
      · rfl

private theorem markTwice (tool : Tool) (a b : Bytes × Bytes) :
    marked tool [a,b] =
      ((classifyKey tool a.1).bind fun first =>
        (classifyKey tool b.1).bind fun second =>
          if first = second then none else
          (storeValue tool blank first a.2).bind fun o =>
            (storeValue tool o second b.2).bind fun out =>
              if wanted tool = 3 then some out else none) := by
  simp only [marked,List.foldlM_cons,List.foldlM_nil,markField]
  cases classifyKey tool a.1 with
  | none => rfl
  | some p =>
    cases h : storeValue tool blank p a.2 with
    | none =>
      cases p <;> cases classifyKey tool b.1 with
      | none => simp_all [slotBit]
      | some q => cases q <;> simp_all [slotBit]
    | some o =>
      cases p <;> cases classifyKey tool b.1 with
      | none => simp_all [slotBit]
      | some q =>
        cases q <;> simp_all [slotBit]
        all_goals cases storeValue tool o _ b.2 <;> simp [eq_comm]

private theorem markedTwo (tool : Tool) (a b : Bytes × Bytes) :
    marked tool [a,b] = orderedBuffers tool [a,b] := by
  rw [markTwice,orderedBuffers]
  rcases keySchema tool with ⟨no,schema,want,_⟩ | ⟨k,extra,schema,want,diff,root⟩
  · rw [schema,show assign [primary tool] [a,b] = none by rfl]
    by_cases ha : a.1 = primary tool <;> by_cases hb : b.1 = primary tool <;>
      simp [classifyKey,no,ha,hb]
  · rw [schema,assign,want]
    by_cases ha : a.1 = primary tool
    · by_cases hb : b.1 = k
      · simp only [classifyKey,ha,hb,extra,Ne.symm diff, diff]
        by_cases ren : tool.tag = 5 <;>
          cases hp : pathBytes false a.2 <;> cases hq : pathBytes false b.2 <;>
          simp [storeValue,ren,root,arg,putPath,blank,hp,hq]
      · by_cases bb : b.1 = primary tool <;>
          simp [classifyKey,ha,extra,bb,hb,Ne.symm hb,Ne.symm diff]
    · by_cases aa : a.1 = k
      · by_cases hb : b.1 = primary tool
        · simp only [classifyKey,aa,hb,extra,diff,Ne.symm diff]
          by_cases ren : tool.tag = 5 <;>
            cases hp : pathBytes false a.2 <;> cases hq : pathBytes false b.2 <;>
            simp [storeValue,ren,root,arg,putPath,blank,hp,hq]
        · by_cases bb : b.1 = k
          · simp [classifyKey,extra,aa,bb,diff]
          · simp [classifyKey,extra,aa,hb,Ne.symm bb,diff]
      · simp [classifyKey,extra,ha,aa,Ne.symm aa]

def closeObject (xs : Bytes) : Bool :=
  match xs with
  | 125 :: rest => (space rest).isEmpty
  | _ => false

def afterFirst (a : Bytes × Bytes) (xs : Bytes) : Option Fields :=
  match xs with
  | 125 :: rest => if (space rest).isEmpty then some [a] else none
  | 44 :: rest => do
    let (b,125 :: last) ← readField rest | none
    if (space last).isEmpty then some [a,b] else none
  | _ => none

def fieldList (xs : Bytes) : Option Fields := do
  let (a,tail) ← readField xs
  afterFirst a tail

def openObject (xs : Bytes) : Option Fields :=
  match space xs with
  | 123 :: tail => fieldList tail
  | _ => none

private theorem openObject_eq {raw : Bytes} (ne : raw ≠ []) (size : raw.length ≤ argsMax)
    (valid : text raw = true) : scanObject raw = openObject raw := by
  have short : ¬raw.length > 65536 := Nat.not_lt.mpr size
  simp only [scanObject,List.isEmpty_eq_false_iff.mpr ne,checkText_eq,valid,decide_eq_false short]
  rfl

private theorem marked_eq (tool : Tool) {fs : Fields} {xs : Bytes} (ok : openObject xs = some fs) :
    marked tool fs = orderedBuffers tool fs := by
  unfold openObject at ok
  split at ok
  · unfold fieldList at ok
    obtain ⟨⟨a,tail⟩,_,res⟩ := Option.bind_eq_some_iff.mp ok
    change afterFirst a tail = some fs at res
    unfold afterFirst at res
    split at res
    · split at res
      · cases res; exact markedOne tool a
      · contradiction
    · obtain ⟨⟨b,last⟩,_,endp⟩ := Option.bind_eq_some_iff.mp res
      split at endp
      · split at endp
        · cases endp; exact markedTwo tool a _
        · contradiction
      · contradiction
    · contradiction
  · contradiction

theorem marked_matches_prepare (f : Frame) {tool : Tool} (tag : Tool.fromTag f.tag = some tool)
    (ne : f.body ≠ []) (size : f.body.length ≤ argsMax) (valid : text f.body = true) :
    (openObject f.body).bind (marked tool) = (prepare f).map outputs := by
  rw [← toolArgsBuffers_eq,toolArgsBuffers,ite_eq_right (by rw [decode_tag_eq tag]; exact Nat.not_le.mpr (Tool.tag_lt tool)),
    tag,openObject_eq ne size valid]
  cases eq : openObject f.body with
  | none => rfl
  | some fs =>
    rw [Option.bind_some,marked_eq tool eq,decode_tag_eq tag]
    rfl

section Frames
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u origin : X86.State σ}

private theorem x441 (h : Cursor toolArgsCode origin s 0x441) :
    ∃ t, Cursor toolArgsCode origin t 0x444 ∧
      gpr t = setReg (gpr s) 5 (gpr s 4) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x444
    (mov_r64_r64_effect_step 0x100000441 0x48 0xe5 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100000441 0x48 0xe5 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 5) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 5,.rip]; simp; exact ne) rfl

private theorem x44d (h : Cursor toolArgsCode origin s 0x44d) :
    ∃ t, Cursor toolArgsCode origin t 0x454 ∧
      gpr t = setReg (gpr s) 4 (gpr s 4 - 0x158) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x454
    (sub_r64_imm32_effect_step 0x10000044d 0x48 0xec 0x158 (by decide) (by decide) (by decide))
    (sub_r64_imm32_effect_exact 0x10000044d 0x48 0xec 0x158 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 4) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 4,.flags,.rip]; simp; exact ne) rfl

private theorem x454 (h : Cursor toolArgsCode origin s 0x454) :
    ∃ t, Cursor toolArgsCode origin t 0x457 ∧
      gpr t = setReg (gpr s) 13 ((dword s 13 ^^^ dword s 13).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x457
    (xor_r32_r32_rex_effect_step 0x100000454 0x45 0xed (by decide) (by decide))
    (xor_r32_r32_rex_effect_exact 0x100000454 0x45 0xed (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 13) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 13,.flags,.rip]; simp; exact ne) rfl

private theorem x457 (h : Cursor toolArgsCode origin s 0x457) :
    ∃ t, Cursor toolArgsCode origin t 0x45a ∧
      gpr t = gpr s ∧
      cond t 7 = !decide ((dword s 7).toNat ≤ 6) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x45a
    (cmp_r32_imm8_effect_step 0x100000457 0xff 0x6 (by decide) (by decide))
    (cmp_r32_imm8_effect_exact 0x100000457 0xff 0x6 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 7) 6 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_7,f,Refine.cmpSpec_CF,cmpSpec_ZF,Refine.toNat_lt_or_beq]
    rfl

private theorem x45a [DataModel σ] (h : Cursor toolArgsCode origin s 0x45a) :
    ∃ t, Cursor toolArgsCode origin t (if cond s 7 then 0xa0c else 0x460) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 7 then 0xa0c else 0x460)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000045a) (jcc_rel32_effect_step 0x10000045a 7 0x5ac) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000045a) (jcc_rel32_effect_exact 0x10000045a 7 0x5ac) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 7 then pcAt 0xa0c else pcAt 0x460) = _; cases cond s 7 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem x460 (h : Cursor toolArgsCode origin s 0x460) :
    ∃ t, Cursor toolArgsCode origin t 0x466 ∧
      gpr t = setReg (gpr s) 0 (((gpr s 2 + (-0x10001#64)).setWidth 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x466
    (lea_r32_effect_step 0x100000460 0 (.base 2 (.d32 0xfffeffff)) (by decide) (by decide) (by decide))
    (lea_r32_effect_exact 0x100000460 0 (.base 2 (.d32 0xfffeffff)) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

private theorem x466 (h : Cursor toolArgsCode origin s 0x466) :
    ∃ t, Cursor toolArgsCode origin t 0x46b ∧
      gpr t = gpr s ∧
      cond t 2 = decide ((dword s 0).toNat < 0xffff0000) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x46b
    (cmp_eax_imm32_effect_step 0x100000466 0xffff0000)
    (cmp_eax_imm32_effect_exact 0x100000466 0xffff0000)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 0) 0xffff0000 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_2,f,Refine.cmpSpec_CF]
    rfl

private theorem x46b [DataModel σ] (h : Cursor toolArgsCode origin s 0x46b) :
    ∃ t, Cursor toolArgsCode origin t (if cond s 2 then 0xa0c else 0x471) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 2 then 0xa0c else 0x471)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000046b) (jcc_rel32_effect_step 0x10000046b 2 0x59b) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000046b) (jcc_rel32_effect_exact 0x10000046b 2 0x59b) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 2 then pcAt 0xa0c else pcAt 0x471) = _; cases cond s 2 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem xa0c (h : Cursor toolArgsCode origin s 0xa0c) :
    ∃ t, Cursor toolArgsCode origin t 0xa0f ∧
      gpr t = setReg (gpr s) 0 ((dword s 13).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xa0f
    (mov_r32_r32_rex_effect_step 0x100000a0c 0x44 0xe8 (by decide) (by decide))
    (mov_r32_r32_rex_effect_exact 0x100000a0c 0x44 0xe8 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

private theorem xa0f (h : Cursor toolArgsCode origin s 0xa0f) :
    ∃ t, Cursor toolArgsCode origin t 0xa16 ∧
      gpr t = setReg (gpr s) 4 (gpr s 4 + 0x158) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xa16
    (add_r64_imm32_effect_step 0x100000a0f 0x48 0xc4 0x158 (by decide) (by decide) (by decide))
    (add_r64_imm32_effect_exact 0x100000a0f 0x48 0xc4 0x158 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 4) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 4,.flags,.rip]; simp; exact ne) rfl

private theorem x471 [DataModel σ] (h : Binary.Site toolArgsCode s 0x471)
    (w : DataWritable s (gpr s 5 + (-60#64)) 4) :
    ∃ t, PutBlock s t 0x474 (gpr s 5 + (-60#64)) (dword s 7) := by
  refine ToolsTrace.putBlock (n := 32) h 0x474 w (dword s 7)
    (mov_m32_r32_low_effect_step_data 0x100000471 7 (.base 5 (.d8 0xc4)) (by decide) (by decide) (by decide))
    (mov_m32_r32_low_effect_exact_data 0x100000471 7 (.base 5 (.d8 0xc4)) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM32R32LowEffect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM32R32LowEffect]) rfl)

private theorem x474 (h : Cursor toolArgsCode origin s 0x474) :
    ∃ t, Cursor toolArgsCode origin t 0x479 ∧
      gpr t = setReg (gpr s) 0 (1) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x479
    (mov_r32_imm32_effect_step 0x100000474 0xb8 (by decide) 0x1)
    (mov_r32_imm32_effect_exact 0x100000474 0xb8 (by decide) 0x1)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

private theorem x479 (h : Cursor toolArgsCode origin s 0x479) :
    ∃ t, Cursor toolArgsCode origin t 0x47c ∧
      gpr t = setReg (gpr s) 14 ((dword s 2).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x47c
    (mov_r32_r32_rex_effect_step 0x100000479 0x41 0xd6 (by decide) (by decide))
    (mov_r32_r32_rex_effect_exact 0x100000479 0x41 0xd6 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 14) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 14,.rip]; simp; exact ne) rfl

private theorem x47c (h : Cursor toolArgsCode origin s 0x47c) :
    ∃ t, Cursor toolArgsCode origin t 0x47f ∧
      gpr t = setReg (gpr s) 12 (gpr s 6) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x47f
    (mov_r64_r64_effect_step 0x10000047c 0x49 0xf4 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x10000047c 0x49 0xf4 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 12) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 12,.rip]; simp; exact ne) rfl

private theorem x47f (h : Cursor toolArgsCode origin s 0x47f) :
    ∃ t, Cursor toolArgsCode origin t 0x480 ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x480
    (nop_effect_step 0x10000047f)
    (nop_effect_exact 0x10000047f)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem x480 (h : Cursor toolArgsCode origin s 0x480) :
    ∃ t, Cursor toolArgsCode origin t 0x483 ∧
      gpr t = gpr s ∧
      cond t 4 = (dword s 14 == 0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x483
    (test_r32_r32_rex_effect_step 0x100000480 0x45 0xf6 (by decide) (by decide))
    (test_r32_r32_rex_effect_exact 0x100000480 0x45 0xf6 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((dword s 14 &&& dword s 14) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,f,BitVec.and_self]

private theorem x483 [DataModel σ] (h : Cursor toolArgsCode origin s 0x483) :
    ∃ t, Cursor toolArgsCode origin t (if cond s 4 then 0x58c else 0x489) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 4 then 0x58c else 0x489)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000483) (jcc_rel32_effect_step 0x100000483 4 0x103) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000483) (jcc_rel32_effect_exact 0x100000483 4 0x103) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x58c else pcAt 0x489) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem x489 (h : Cursor toolArgsCode origin s 0x489) :
    ∃ t, Cursor toolArgsCode origin t 0x48c ∧
      gpr t = setReg (gpr s) 7 ((dword s 14).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x48c
    (mov_r32_r32_rex_effect_step 0x100000489 0x44 0xf7 (by decide) (by decide))
    (mov_r32_r32_rex_effect_exact 0x100000489 0x44 0xf7 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

private theorem x48c [DataModel σ] (h : Cursor toolArgsCode origin s 0x48c) (rd : DataReadable s (gpr s 12 + 0) 1) :
    ∃ t, Cursor toolArgsCode origin t 0x491 ∧
      gpr t = setReg (gpr s) 3 ((memLoad s.external (gpr s 12 + 0) 8).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x491
    (movzx_r32_m8_rex_effect_step_data 0x10000048c 0x41 (by decide) 3 (.sib 12 none 0 .none) (by decide) (by decide) (by decide))
    (movzx_r32_m8_rex_effect_exact_data 0x10000048c 0x41 (by decide) 3 (.sib 12 none 0 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 3) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 3,.rip]; simp; exact ne) rfl

private theorem x491 (h : Cursor toolArgsCode origin s 0x491) :
    ∃ t, Cursor toolArgsCode origin t 0x494 ∧
      gpr t = setReg (gpr s) 12 (gpr s 12 + 1) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x494
    (inc_r64_effect_step 0x100000491 0x49 0xc4 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x100000491 0x49 0xc4 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 12) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 12,.flags,.rip]; simp; exact ne) rfl

private theorem x494 (h : Cursor toolArgsCode origin s 0x494) :
    ∃ t, Cursor toolArgsCode origin t 0x498 ∧
      gpr t = setReg (gpr s) 10 (((gpr s 7 + (-1#64)).setWidth 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x498
    (lea_r32_rex_effect_step 0x100000494 0x44 (by decide) 2 (.base 7 (.d8 0xff)) (by decide) (by decide) (by decide))
    (lea_r32_rex_effect_exact 0x100000494 0x44 (by decide) 2 (.base 7 (.d8 0xff)) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 10) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 10,.rip]; simp; exact ne) rfl

private theorem x498 (h : Cursor toolArgsCode origin s 0x498) :
    ∃ t, Cursor toolArgsCode origin t 0x49b ∧
      gpr t = setReg (gpr s) 15 (mergeGPR 8 1 (gpr s 15)) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x49b
    (mov_r8_imm8_rex_effect_step 0x100000498 0x41 (by decide) 0xb7 (by decide) 0x1)
    (mov_r8_imm8_rex_effect_exact 0x100000498 0x41 (by decide) 0xb7 (by decide) 0x1)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 15) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 15,.rip]; simp; exact ne) rfl

private theorem x49b (h : Cursor toolArgsCode origin s 0x49b) :
    ∃ t, Cursor toolArgsCode origin t 0x49d ∧
      gpr t = gpr s ∧
      cond t 4 = (dword s 3 == 0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x49d
    (test_r32_r32_effect_step 0x10000049b 0xdb (by decide))
    (test_r32_r32_effect_exact 0x10000049b 0xdb (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((dword s 3 &&& dword s 3) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,f,BitVec.and_self]

private theorem x49d [DataModel σ] (h : Cursor toolArgsCode origin s 0x49d) :
    ∃ t, Cursor toolArgsCode origin t (if cond s 4 then 0x4e0 else 0x49f) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 4 then 0x4e0 else 0x49f)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000049d) (jcc_rel8_effect_step 0x10000049d 4 0x41) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000049d) (jcc_rel8_effect_exact 0x10000049d 4 0x41) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x4e0 else pcAt 0x49f) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem x49f (h : Cursor toolArgsCode origin s 0x49f) :
    ∃ t, Cursor toolArgsCode origin t 0x4a1 ∧
      gpr t = gpr s ∧
      cond t 8 = (octet s 3).msb := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x4a1
    (test_r8_r8_effect_step 0x10000049f 0xdb (by decide) (by decide) (by decide))
    (test_r8_r8_effect_exact 0x10000049f 0xdb (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).SF = (octet s 3 &&& octet s 3).msb := e.flags.2.2.2.2.1
    rw [CoreTransfer.cond,condHolds_8,f,BitVec.and_self]

private theorem x4a1 [DataModel σ] (h : Cursor toolArgsCode origin s 0x4a1) :
    ∃ t, Cursor toolArgsCode origin t (if cond s 8 then 0x4b0 else 0x4a3) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 8 then 0x4b0 else 0x4a3)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000004a1) (jcc_rel8_effect_step 0x1000004a1 8 0xd) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000004a1) (jcc_rel8_effect_exact 0x1000004a1 8 0xd) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 8 then pcAt 0x4b0 else pcAt 0x4a3) = _; cases cond s 8 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem x4a3 (h : Cursor toolArgsCode origin s 0x4a3) :
    ∃ t, Cursor toolArgsCode origin t 0x4a6 ∧
      gpr t = setReg (gpr s) 15 ((dword s 15 ^^^ dword s 15).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x4a6
    (xor_r32_r32_rex_effect_step 0x1000004a3 0x45 0xff (by decide) (by decide))
    (xor_r32_r32_rex_effect_exact 0x1000004a3 0x45 0xff (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 15) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 15,.flags,.rip]; simp; exact ne) rfl

private theorem x4a6 [DataModel σ] [StackModel σ] (h : Cursor toolArgsCode origin s 0x4a6) :
    ∃ t, Cursor toolArgsCode origin t 0x4e0 ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x4e0
    (jmp_rel8_effect_step_data 0x1000004a6 0x38 (Nat.lt_of_lt_of_le (by decide) h.wide))
    (jmp_rel8_effect_exact_data 0x1000004a6 0x38 (Nat.lt_of_lt_of_le (by decide) h.wide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem x4b0 (h : Cursor toolArgsCode origin s 0x4b0) :
    ∃ t, Cursor toolArgsCode origin t 0x4b4 ∧
      gpr t = setReg (gpr s) 11 (((gpr s 3 + 11).setWidth 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x4b4
    (lea_r32_rex_effect_step 0x1000004b0 0x44 (by decide) 3 (.base 3 (.d8 0xb)) (by decide) (by decide) (by decide))
    (lea_r32_rex_effect_exact 0x1000004b0 0x44 (by decide) 3 (.base 3 (.d8 0xb)) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 11) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 11,.rip]; simp; exact ne) rfl

private theorem x4b4 (h : Cursor toolArgsCode origin s 0x4b4) :
    ∃ t, Cursor toolArgsCode origin t 0x4b8 ∧
      gpr t = gpr s ∧
      cond t 2 = decide ((octet s 11).toNat < 205) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x4b8
    (cmp_r8_imm8_rex_effect_step 0x1000004b4 0x41 0xfb 0xcd (by decide) (by decide) (by decide))
    (cmp_r8_imm8_rex_effect_exact 0x1000004b4 0x41 0xfb 0xcd (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (octet s 11) 205 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_2,f,Refine.cmpSpec_CF]
    rfl

private theorem x4b8 [DataModel σ] (h : Cursor toolArgsCode origin s 0x4b8) :
    ∃ t, Cursor toolArgsCode origin t (if cond s 2 then 0x4e0 else 0x4ba) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 2 then 0x4e0 else 0x4ba)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000004b8) (jcc_rel8_effect_step 0x1000004b8 2 0x26) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000004b8) (jcc_rel8_effect_exact 0x1000004b8 2 0x26) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 2 then pcAt 0x4e0 else pcAt 0x4ba) = _; cases cond s 2 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem x4ba (h : Cursor toolArgsCode origin s 0x4ba) :
    ∃ t, Cursor toolArgsCode origin t 0x4bd ∧
      gpr t = gpr s ∧
      cond t 2 = decide ((octet s 3).toNat < 240) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x4bd
    (cmp_r8_imm8_effect_step 0x1000004ba 0xfb 0xf0 (by decide) (by decide) (by decide))
    (cmp_r8_imm8_effect_exact 0x1000004ba 0xfb 0xf0 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (octet s 3) 240 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_2,f,Refine.cmpSpec_CF]
    rfl

private theorem x4bd (h : Cursor toolArgsCode origin s 0x4bd) :
    ∃ t, Cursor toolArgsCode origin t 0x4c3 ∧
      gpr t = setReg (gpr s) 11 (3) ∧
      cond t 2 = cond s 2 := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x4c3
    (mov_r32_imm32_rex_effect_step 0x1000004bd 0x41 0xbb (by decide) (by decide) 0x3)
    (mov_r32_imm32_rex_effect_exact 0x1000004bd 0x41 0xbb (by decide) (by decide) 0x3)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · refine written (t := t) (s := s) (d := 11) e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 11,.rip]; simp; exact ne) rfl
  · have f : CoreTransfer.status t = CoreTransfer.status s :=
      e.agrees.agree .flags (by change _ ∉ [Component.reg 11,.rip]; decide) rfl
    rw [CoreTransfer.cond,CoreTransfer.cond,f]

private theorem x4c3 (h : Cursor toolArgsCode origin s 0x4c3) :
    ∃ t, Cursor toolArgsCode origin t 0x4c7 ∧
      gpr t = setReg (gpr s) 11 ((dword s 11 - (0 + BitVec.ofNat 32 (CoreTransfer.status s).CF.toNat)).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x4c7
    (X86Proofs.Lift.StepEffect.atFlags fun c => (sbb_r32_imm8_rex_effect_step 0x1000004c3 0x41 0xdb 0x0 c (by decide) (by decide) (by decide)))
    (X86Proofs.Lift.StepExact.atFlags fun c => (sbb_r32_imm8_rex_effect_exact 0x1000004c3 0x41 0xdb 0x0 c (by decide) (by decide) (by decide)))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 11) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 11,.flags,.rip]; simp; exact ne) rfl

private theorem x4c7 (h : Cursor toolArgsCode origin s 0x4c7) :
    ∃ t, Cursor toolArgsCode origin t 0x4ca ∧
      gpr t = gpr s ∧
      cond t 2 = decide ((octet s 3).toNat < 224) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x4ca
    (cmp_r8_imm8_effect_step 0x1000004c7 0xfb 0xe0 (by decide) (by decide) (by decide))
    (cmp_r8_imm8_effect_exact 0x1000004c7 0xfb 0xe0 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (octet s 3) 224 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_2,f,Refine.cmpSpec_CF]
    rfl

private theorem x4ca (h : Cursor toolArgsCode origin s 0x4ca) :
    ∃ t, Cursor toolArgsCode origin t 0x4ce ∧
      gpr t = setReg (gpr s) 11 ((if cond s 2 then dword s 0 else dword s 11).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x4ce
    (X86Proofs.Lift.StepEffect.atFlags fun c => (cmov_r32_r32_rex_effect_step 0x1000004ca 2 0x44 (by decide) 0xd8 (by decide) c))
    (X86Proofs.Lift.StepExact.atFlags fun c => (cmov_r32_r32_rex_effect_exact 0x1000004ca 2 0x44 (by decide) 0xd8 (by decide) c))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 11) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 11,.rip]; simp; exact ne) rfl

private theorem x4ce (h : Cursor toolArgsCode origin s 0x4ce) :
    ∃ t, Cursor toolArgsCode origin t 0x4d1 ∧
      gpr t = setReg (gpr s) 14 ((dword s 10).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x4d1
    (mov_r32_r32_rex_effect_step 0x1000004ce 0x45 0xd6 (by decide) (by decide))
    (mov_r32_r32_rex_effect_exact 0x1000004ce 0x45 0xd6 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 14) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 14,.rip]; simp; exact ne) rfl

private theorem x4d1 (h : Cursor toolArgsCode origin s 0x4d1) :
    ∃ t, Cursor toolArgsCode origin t 0x4d4 ∧
      gpr t = setReg (gpr s) 14 ((dword s 14 - dword s 11).setWidth 64) ∧
      cond t 3 = !decide ((dword s 14).toNat < (dword s 11 : BitVec 32).toNat) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x4d4
    (sub_r32_r32_rex_effect_step 0x1000004d1 0x45 0xde (by decide) (by decide))
    (sub_r32_r32_rex_effect_exact 0x1000004d1 0x45 0xde (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · refine written (t := t) (s := s) (d := 14) e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 14,.flags,.rip]; simp; exact ne) rfl
  · have f : (CoreTransfer.status t).CF = decide ((dword s 14).toNat < (dword s 11 : BitVec 32).toNat) := e.flags.1
    rw [CoreTransfer.cond,condHolds_3,f]

private theorem x4d4 [DataModel σ] (h : Cursor toolArgsCode origin s 0x4d4) :
    ∃ t, Cursor toolArgsCode origin t (if cond s 3 then 0x4ed else 0x4d6) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 3 then 0x4ed else 0x4d6)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000004d4) (jcc_rel8_effect_step 0x1000004d4 3 0x17) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000004d4) (jcc_rel8_effect_exact 0x1000004d4 3 0x17) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 3 then pcAt 0x4ed else pcAt 0x4d6) = _; cases cond s 3 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem x4d6 (h : Cursor toolArgsCode origin s 0x4d6) :
    ∃ t, Cursor toolArgsCode origin t 0x4e0 ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x4e0
    (nop_m_effect_step 0x1000004d6 [0x66, 0x2E] (by decide) (by decide) (.sib 0 (some 0) 0 (.d32 0x0)) (by decide) (by decide) (by decide))
    (nop_m_effect_exact 0x1000004d6 [0x66, 0x2E] (by decide) (by decide) (.sib 0 (some 0) 0 (.d32 0x0)) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem x4e0 (h : Cursor toolArgsCode origin s 0x4e0) :
    ∃ t, Cursor toolArgsCode origin t 0x4e3 ∧
      gpr t = setReg (gpr s) 14 ((dword s 10).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x4e3
    (mov_r32_r32_rex_effect_step 0x1000004e0 0x45 0xd6 (by decide) (by decide))
    (mov_r32_r32_rex_effect_exact 0x1000004e0 0x45 0xd6 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 14) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 14,.rip]; simp; exact ne) rfl

private theorem x4e3 (h : Cursor toolArgsCode origin s 0x4e3) :
    ∃ t, Cursor toolArgsCode origin t 0x4e6 ∧
      gpr t = gpr s ∧
      cond t 4 = (octet s 15 == 0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x4e6
    (test_r8_r8_rex_effect_step 0x1000004e3 0x45 0xff (by decide) (by decide))
    (test_r8_r8_rex_effect_exact 0x1000004e3 0x45 0xff (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((octet s 15 &&& octet s 15) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,f,BitVec.and_self]

private theorem x4e6 [DataModel σ] (h : Cursor toolArgsCode origin s 0x4e6) :
    ∃ t, Cursor toolArgsCode origin t (if cond s 4 then 0x480 else 0x4e8) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 4 then 0x480 else 0x4e8)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000004e6) (jcc_rel8_effect_step 0x1000004e6 4 0x98) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000004e6) (jcc_rel8_effect_exact 0x1000004e6 4 0x98) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x480 else pcAt 0x4e8) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem x4e8 [DataModel σ] [StackModel σ] (h : Cursor toolArgsCode origin s 0x4e8) :
    ∃ t, Cursor toolArgsCode origin t 0x584 ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x584
    (jmp_rel32_effect_step_data 0x1000004e8 0x97 (Nat.lt_of_lt_of_le (by decide) h.wide))
    (jmp_rel32_effect_exact_data 0x1000004e8 0x97 (Nat.lt_of_lt_of_le (by decide) h.wide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem x4ed (h : Cursor toolArgsCode origin s 0x4ed) :
    ∃ t, Cursor toolArgsCode origin t 0x4f3 ∧
      gpr t = gpr s ∧
      cond t 15 = !decide ((dword s 3).toInt ≤ 239) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x4f3
    (cmp_r32_imm32_effect_step 0x1000004ed 0xfb 0xef (by decide) (by decide))
    (cmp_r32_imm32_effect_exact 0x1000004ed 0xfb 0xef (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 3) 0xef := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_15,f,cmpSpec_ZF,Refine.cmpSpec_lt,Refine.beq_or_toInt_lt]
    rfl

private theorem x4f3 [DataModel σ] (h : Cursor toolArgsCode origin s 0x4f3) :
    ∃ t, Cursor toolArgsCode origin t (if cond s 15 then 0x51e else 0x4f5) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 15 then 0x51e else 0x4f5)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000004f3) (jcc_rel8_effect_step 0x1000004f3 15 0x29) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000004f3) (jcc_rel8_effect_exact 0x1000004f3 15 0x29) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 15 then pcAt 0x51e else pcAt 0x4f5) = _; cases cond s 15 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem x4f5 (h : Cursor toolArgsCode origin s 0x4f5) :
    ∃ t, Cursor toolArgsCode origin t 0x4fb ∧
      gpr t = gpr s ∧
      cond t 4 = (dword s 3 == 224) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x4fb
    (cmp_r32_imm32_effect_step 0x1000004f5 0xfb 0xe0 (by decide) (by decide))
    (cmp_r32_imm32_effect_exact 0x1000004f5 0xfb 0xe0 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 3) 224 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF]

private theorem x4fb [DataModel σ] (h : Cursor toolArgsCode origin s 0x4fb) :
    ∃ t, Cursor toolArgsCode origin t (if cond s 4 then 0x563 else 0x4fd) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 4 then 0x563 else 0x4fd)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000004fb) (jcc_rel8_effect_step 0x1000004fb 4 0x66) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000004fb) (jcc_rel8_effect_exact 0x1000004fb 4 0x66) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x563 else pcAt 0x4fd) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem x4fd (h : Cursor toolArgsCode origin s 0x4fd) :
    ∃ t, Cursor toolArgsCode origin t 0x503 ∧
      gpr t = gpr s ∧
      cond t 5 = !(dword s 3 == 237) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x503
    (cmp_r32_imm32_effect_step 0x1000004fd 0xfb 0xed (by decide) (by decide))
    (cmp_r32_imm32_effect_exact 0x1000004fd 0xfb 0xed (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 3) 237 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

private theorem x503 [DataModel σ] (h : Cursor toolArgsCode origin s 0x503) :
    ∃ t, Cursor toolArgsCode origin t (if cond s 5 then 0x53c else 0x505) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 5 then 0x53c else 0x505)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000503) (jcc_rel8_effect_step 0x100000503 5 0x37) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000503) (jcc_rel8_effect_exact 0x100000503 5 0x37) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0x53c else pcAt 0x505) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem x50c (h : Cursor toolArgsCode origin s 0x50c) :
    ∃ t, Cursor toolArgsCode origin t 0x512 ∧
      gpr t = gpr s ∧
      cond t 4 = (dword s 3 == 244) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x512
    (cmp_r32_imm32_effect_step 0x10000050c 0xfb 0xf4 (by decide) (by decide))
    (cmp_r32_imm32_effect_exact 0x10000050c 0xfb 0xf4 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 3) 244 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF]

private theorem x512 [DataModel σ] (h : Cursor toolArgsCode origin s 0x512) :
    ∃ t, Cursor toolArgsCode origin t (if cond s 4 then 0x535 else 0x514) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 4 then 0x535 else 0x514)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000512) (jcc_rel8_effect_step 0x100000512 4 0x21) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000512) (jcc_rel8_effect_exact 0x100000512 4 0x21) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x535 else pcAt 0x514) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem x514 (h : Cursor toolArgsCode origin s 0x514) :
    ∃ t, Cursor toolArgsCode origin t 0x51a ∧
      gpr t = gpr s ∧
      cond t 4 = (dword s 3 == 240) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x51a
    (cmp_r32_imm32_effect_step 0x100000514 0xfb 0xf0 (by decide) (by decide))
    (cmp_r32_imm32_effect_exact 0x100000514 0xfb 0xf0 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 3) 240 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF]

private theorem x51a [DataModel σ] (h : Cursor toolArgsCode origin s 0x51a) :
    ∃ t, Cursor toolArgsCode origin t (if cond s 4 then 0x526 else 0x51c) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 4 then 0x526 else 0x51c)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000051a) (jcc_rel8_effect_step 0x10000051a 4 0xa) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000051a) (jcc_rel8_effect_exact 0x10000051a 4 0xa) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x526 else pcAt 0x51c) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem x51e (h : Cursor toolArgsCode origin s 0x51e) :
    ∃ t, Cursor toolArgsCode origin t 0x524 ∧
      gpr t = gpr s ∧
      cond t 5 = !(dword s 3 == 240) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x524
    (cmp_r32_imm32_effect_step 0x10000051e 0xfb 0xf0 (by decide) (by decide))
    (cmp_r32_imm32_effect_exact 0x10000051e 0xfb 0xf0 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 3) 240 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

private theorem x524 [DataModel σ] (h : Cursor toolArgsCode origin s 0x524) :
    ∃ t, Cursor toolArgsCode origin t (if cond s 5 then 0x52d else 0x526) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 5 then 0x52d else 0x526)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000524) (jcc_rel8_effect_step 0x100000524 5 0x7) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000524) (jcc_rel8_effect_exact 0x100000524 5 0x7) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0x52d else pcAt 0x526) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem x52d (h : Cursor toolArgsCode origin s 0x52d) :
    ∃ t, Cursor toolArgsCode origin t 0x533 ∧
      gpr t = gpr s ∧
      cond t 5 = !(dword s 3 == 244) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x533
    (cmp_r32_imm32_effect_step 0x10000052d 0xfb 0xf4 (by decide) (by decide))
    (cmp_r32_imm32_effect_exact 0x10000052d 0xfb 0xf4 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 3) 244 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

private theorem x533 [DataModel σ] (h : Cursor toolArgsCode origin s 0x533) :
    ∃ t, Cursor toolArgsCode origin t (if cond s 5 then 0x53c else 0x535) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 5 then 0x53c else 0x535)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000533) (jcc_rel8_effect_step 0x100000533 5 0x7) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000533) (jcc_rel8_effect_exact 0x100000533 5 0x7) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0x53c else pcAt 0x535) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem x56e (h : Cursor toolArgsCode origin s 0x56e) :
    ∃ t, Cursor toolArgsCode origin t 0x574 ∧
      gpr t = gpr s ∧
      cond t 4 = (dword s 3 == 244) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x574
    (cmp_r32_imm32_effect_step 0x10000056e 0xfb 0xf4 (by decide) (by decide))
    (cmp_r32_imm32_effect_exact 0x10000056e 0xfb 0xf4 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 3) 244 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF]

private theorem x574 [DataModel σ] (h : Cursor toolArgsCode origin s 0x574) :
    ∃ t, Cursor toolArgsCode origin t (if cond s 4 then 0x535 else 0x576) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 4 then 0x535 else 0x576)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000574) (jcc_rel8_effect_step 0x100000574 4 0xbf) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000574) (jcc_rel8_effect_exact 0x100000574 4 0xbf) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x535 else pcAt 0x576) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem x576 (h : Cursor toolArgsCode origin s 0x576) :
    ∃ t, Cursor toolArgsCode origin t 0x57c ∧
      gpr t = gpr s ∧
      cond t 5 = !(dword s 3 == 240) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x57c
    (cmp_r32_imm32_effect_step 0x100000576 0xfb 0xf0 (by decide) (by decide))
    (cmp_r32_imm32_effect_exact 0x100000576 0xfb 0xf0 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 3) 240 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

private theorem x57c [DataModel σ] (h : Cursor toolArgsCode origin s 0x57c) :
    ∃ t, Cursor toolArgsCode origin t (if cond s 5 then 0x4fd else 0x582) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 5 then 0x4fd else 0x582)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000057c) (jcc_rel32_effect_step 0x10000057c 5 0xffffff7b) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000057c) (jcc_rel32_effect_exact 0x10000057c 5 0xffffff7b) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0x4fd else pcAt 0x582) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem x505 [DataModel σ] (h : Cursor toolArgsCode origin s 0x505) (rd : DataReadable s (gpr s 12 + 0) 1) :
    ∃ t, Cursor toolArgsCode origin t 0x50a ∧
      gpr t = gpr s ∧
      cond t 7 = !decide ((memLoad s.external (gpr s 12 + 0) 8).toNat ≤ 159) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x50a
    (cmp_m8_imm8_rex_effect_step_data 0x100000505 0x41 (by decide) (.sib 12 none 0 .none) (by decide) (by decide) (by decide) 0x9f)
    (cmp_m8_imm8_rex_effect_exact_data 0x100000505 0x41 (by decide) (.sib 12 none 0 .none) (by decide) (by decide) (by decide) 0x9f)
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (memLoad s.external (gpr s 12 + 0) 8) 159 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_7,f,Refine.cmpSpec_CF,cmpSpec_ZF,Refine.toNat_lt_or_beq]
    rfl

private theorem x50a [DataModel σ] (h : Cursor toolArgsCode origin s 0x50a) :
    ∃ t, Cursor toolArgsCode origin t (if cond s 7 then 0x4e0 else 0x50c) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 7 then 0x4e0 else 0x50c)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000050a) (jcc_rel8_effect_step 0x10000050a 7 0xd4) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000050a) (jcc_rel8_effect_exact 0x10000050a 7 0xd4) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 7 then pcAt 0x4e0 else pcAt 0x50c) = _; cases cond s 7 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem x526 [DataModel σ] (h : Cursor toolArgsCode origin s 0x526) (rd : DataReadable s (gpr s 12 + 0) 1) :
    ∃ t, Cursor toolArgsCode origin t 0x52b ∧
      gpr t = gpr s ∧
      cond t 2 = decide ((memLoad s.external (gpr s 12 + 0) 8).toNat < 144) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x52b
    (cmp_m8_imm8_rex_effect_step_data 0x100000526 0x41 (by decide) (.sib 12 none 0 .none) (by decide) (by decide) (by decide) 0x90)
    (cmp_m8_imm8_rex_effect_exact_data 0x100000526 0x41 (by decide) (.sib 12 none 0 .none) (by decide) (by decide) (by decide) 0x90)
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (memLoad s.external (gpr s 12 + 0) 8) 144 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_2,f,Refine.cmpSpec_CF]
    rfl

private theorem x52b [DataModel σ] (h : Cursor toolArgsCode origin s 0x52b) :
    ∃ t, Cursor toolArgsCode origin t (if cond s 2 then 0x4e0 else 0x52d) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 2 then 0x4e0 else 0x52d)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000052b) (jcc_rel8_effect_step 0x10000052b 2 0xb3) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000052b) (jcc_rel8_effect_exact 0x10000052b 2 0xb3) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 2 then pcAt 0x4e0 else pcAt 0x52d) = _; cases cond s 2 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem x535 [DataModel σ] (h : Cursor toolArgsCode origin s 0x535) (rd : DataReadable s (gpr s 12 + 0) 1) :
    ∃ t, Cursor toolArgsCode origin t 0x53a ∧
      gpr t = gpr s ∧
      cond t 7 = !decide ((memLoad s.external (gpr s 12 + 0) 8).toNat ≤ 143) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x53a
    (cmp_m8_imm8_rex_effect_step_data 0x100000535 0x41 (by decide) (.sib 12 none 0 .none) (by decide) (by decide) (by decide) 0x8f)
    (cmp_m8_imm8_rex_effect_exact_data 0x100000535 0x41 (by decide) (.sib 12 none 0 .none) (by decide) (by decide) (by decide) 0x8f)
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (memLoad s.external (gpr s 12 + 0) 8) 143 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_7,f,Refine.cmpSpec_CF,cmpSpec_ZF,Refine.toNat_lt_or_beq]
    rfl

private theorem x53a [DataModel σ] (h : Cursor toolArgsCode origin s 0x53a) :
    ∃ t, Cursor toolArgsCode origin t (if cond s 7 then 0x4e0 else 0x53c) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 7 then 0x4e0 else 0x53c)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000053a) (jcc_rel8_effect_step 0x10000053a 7 0xa4) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000053a) (jcc_rel8_effect_exact 0x10000053a 7 0xa4) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 7 then pcAt 0x4e0 else pcAt 0x53c) = _; cases cond s 7 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem x563 [DataModel σ] (h : Cursor toolArgsCode origin s 0x563) (rd : DataReadable s (gpr s 12 + 0) 1) :
    ∃ t, Cursor toolArgsCode origin t 0x568 ∧
      gpr t = gpr s ∧
      cond t 2 = decide ((memLoad s.external (gpr s 12 + 0) 8).toNat < 160) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x568
    (cmp_m8_imm8_rex_effect_step_data 0x100000563 0x41 (by decide) (.sib 12 none 0 .none) (by decide) (by decide) (by decide) 0xa0)
    (cmp_m8_imm8_rex_effect_exact_data 0x100000563 0x41 (by decide) (.sib 12 none 0 .none) (by decide) (by decide) (by decide) 0xa0)
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (memLoad s.external (gpr s 12 + 0) 8) 160 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_2,f,Refine.cmpSpec_CF]
    rfl

private theorem x568 [DataModel σ] (h : Cursor toolArgsCode origin s 0x568) :
    ∃ t, Cursor toolArgsCode origin t (if cond s 2 then 0x4e0 else 0x56e) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 2 then 0x4e0 else 0x56e)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000568) (jcc_rel32_effect_step 0x100000568 2 0xffffff72) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000568) (jcc_rel32_effect_exact 0x100000568 2 0xffffff72) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 2 then pcAt 0x4e0 else pcAt 0x56e) = _; cases cond s 2 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem x51c [DataModel σ] [StackModel σ] (h : Cursor toolArgsCode origin s 0x51c) :
    ∃ t, Cursor toolArgsCode origin t 0x53c ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x53c
    (jmp_rel8_effect_step_data 0x10000051c 0x1e (Nat.lt_of_lt_of_le (by decide) h.wide))
    (jmp_rel8_effect_exact_data 0x10000051c 0x1e (Nat.lt_of_lt_of_le (by decide) h.wide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem x53c (h : Cursor toolArgsCode origin s 0x53c) :
    ∃ t, Cursor toolArgsCode origin t 0x53f ∧
      gpr t = setReg (gpr s) 11 ((dword s 11 - 1).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x53f
    (dec_r32_rex_effect_step 0x10000053c 0x41 0xcb (by decide) (by decide) (by decide))
    (dec_r32_rex_effect_exact 0x10000053c 0x41 0xcb (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 11) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 11,.flags,.rip]; simp; exact ne) rfl

private theorem x53f (h : Cursor toolArgsCode origin s 0x53f) :
    ∃ t, Cursor toolArgsCode origin t 0x540 ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x540
    (nop_effect_step 0x10000053f)
    (nop_effect_exact 0x10000053f)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem x540 [DataModel σ] (h : Cursor toolArgsCode origin s 0x540) (rd : DataReadable s (gpr s 12 + 0) 1) :
    ∃ t, Cursor toolArgsCode origin t 0x545 ∧
      gpr t = setReg (gpr s) 3 ((memLoad s.external (gpr s 12 + 0) 8).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x545
    (movzx_r32_m8_rex_effect_step_data 0x100000540 0x41 (by decide) 3 (.sib 12 none 0 .none) (by decide) (by decide) (by decide))
    (movzx_r32_m8_rex_effect_exact_data 0x100000540 0x41 (by decide) 3 (.sib 12 none 0 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 3) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 3,.rip]; simp; exact ne) rfl

private theorem x545 (h : Cursor toolArgsCode origin s 0x545) :
    ∃ t, Cursor toolArgsCode origin t 0x548 ∧
      gpr t = setReg (gpr s) 12 (gpr s 12 + 1) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x548
    (inc_r64_effect_step 0x100000545 0x49 0xc4 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x100000545 0x49 0xc4 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 12) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 12,.flags,.rip]; simp; exact ne) rfl

private theorem x548 (h : Cursor toolArgsCode origin s 0x548) :
    ∃ t, Cursor toolArgsCode origin t 0x54b ∧
      gpr t = setReg (gpr s) 3 (mergeGPR 8 (octet s 3 &&& 192) (gpr s 3)) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x54b
    (and_r8_imm8_effect_step 0x100000548 0xe3 0xc0 (by decide) (by decide) (by decide))
    (and_r8_imm8_effect_exact 0x100000548 0xe3 0xc0 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 3) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 3,.flags,.rip]; simp; exact ne) rfl

private theorem x54b (h : Cursor toolArgsCode origin s 0x54b) :
    ∃ t, Cursor toolArgsCode origin t 0x54f ∧
      gpr t = setReg (gpr s) 11 ((dword s 11 - 1).setWidth 64) ∧
      cond t 2 = decide ((dword s 11).toNat < (1 : BitVec 32).toNat) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x54f
    (sub_r32_imm8_rex_effect_step 0x10000054b 0x41 0xeb 0x1 (by decide) (by decide) (by decide))
    (sub_r32_imm8_rex_effect_exact 0x10000054b 0x41 0xeb 0x1 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · refine written (t := t) (s := s) (d := 11) e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 11,.flags,.rip]; simp; exact ne) rfl
  · have f : (CoreTransfer.status t).CF = decide ((dword s 11).toNat < (1 : BitVec 32).toNat) := e.flags.1
    rw [CoreTransfer.cond,condHolds_2,f]

private theorem x54f (h : Cursor toolArgsCode origin s 0x54f) :
    ∃ t, Cursor toolArgsCode origin t 0x553 ∧
      gpr t = setReg (gpr s) 10 (mergeGPR 8 (if cond s 2 then 1 else 0) (gpr s 10)) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x553
    (X86Proofs.Lift.StepEffect.atFlags fun c => (setcc_r8_rex_effect_step 0x10000054f 2 0x41 (by decide) 0xc2 (by decide) c))
    (X86Proofs.Lift.StepExact.atFlags fun c => (setcc_r8_rex_effect_exact 0x10000054f 2 0x41 (by decide) 0xc2 (by decide) c))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 10) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 10,.rip]; simp; exact ne) rfl

private theorem x553 (h : Cursor toolArgsCode origin s 0x553) :
    ∃ t, Cursor toolArgsCode origin t 0x556 ∧
      gpr t = gpr s ∧
      cond t 5 = !(octet s 3 == 128) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x556
    (cmp_r8_imm8_effect_step 0x100000553 0xfb 0x80 (by decide) (by decide) (by decide))
    (cmp_r8_imm8_effect_exact 0x100000553 0xfb 0x80 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (octet s 3) 128 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

private theorem x556 (h : Cursor toolArgsCode origin s 0x556) :
    ∃ t, Cursor toolArgsCode origin t 0x55a ∧
      gpr t = setReg (gpr s) 15 (mergeGPR 8 (if cond s 5 then 1 else 0) (gpr s 15)) ∧
      cond t 5 = cond s 5 := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x55a
    (X86Proofs.Lift.StepEffect.atFlags fun c => (setcc_r8_rex_effect_step 0x100000556 5 0x41 (by decide) 0xc7 (by decide) c))
    (X86Proofs.Lift.StepExact.atFlags fun c => (setcc_r8_rex_effect_exact 0x100000556 5 0x41 (by decide) 0xc7 (by decide) c))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · refine written (t := t) (s := s) (d := 15) e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 15,.rip]; simp; exact ne) rfl
  · have f : CoreTransfer.status t = CoreTransfer.status s :=
      e.agrees.agree .flags (by change _ ∉ [Component.reg 15,.rip]; decide) rfl
    rw [CoreTransfer.cond,CoreTransfer.cond,f]

private theorem x55a [DataModel σ] (h : Cursor toolArgsCode origin s 0x55a) :
    ∃ t, Cursor toolArgsCode origin t (if cond s 5 then 0x4e3 else 0x55c) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 5 then 0x4e3 else 0x55c)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000055a) (jcc_rel8_effect_step 0x10000055a 5 0x87) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000055a) (jcc_rel8_effect_exact 0x10000055a 5 0x87) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0x4e3 else pcAt 0x55c) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem x55c (h : Cursor toolArgsCode origin s 0x55c) :
    ∃ t, Cursor toolArgsCode origin t 0x55f ∧
      gpr t = gpr s ∧
      cond t 4 = (octet s 10 == 0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x55f
    (test_r8_r8_rex_effect_step 0x10000055c 0x45 0xd2 (by decide) (by decide))
    (test_r8_r8_rex_effect_exact 0x10000055c 0x45 0xd2 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((octet s 10 &&& octet s 10) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,f,BitVec.and_self]

private theorem x55f [DataModel σ] (h : Cursor toolArgsCode origin s 0x55f) :
    ∃ t, Cursor toolArgsCode origin t (if cond s 4 then 0x540 else 0x561) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 4 then 0x540 else 0x561)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000055f) (jcc_rel8_effect_step 0x10000055f 4 0xdf) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000055f) (jcc_rel8_effect_exact 0x10000055f 4 0xdf) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x540 else pcAt 0x561) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem x561 [DataModel σ] [StackModel σ] (h : Cursor toolArgsCode origin s 0x561) :
    ∃ t, Cursor toolArgsCode origin t 0x4e3 ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x4e3
    (jmp_rel8_effect_step_data 0x100000561 0x80 (Nat.lt_of_lt_of_le (by decide) h.wide))
    (jmp_rel8_effect_exact_data 0x100000561 0x80 (Nat.lt_of_lt_of_le (by decide) h.wide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem x584 (h : Cursor toolArgsCode origin s 0x584) :
    ∃ t, Cursor toolArgsCode origin t 0x586 ∧
      gpr t = gpr s ∧
      cond t 5 = !(dword s 7 == 0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x586
    (test_r32_r32_effect_step 0x100000584 0xff (by decide))
    (test_r32_r32_effect_exact 0x100000584 0xff (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((dword s 7 &&& dword s 7) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_5,f,BitVec.and_self]

private theorem x586 [DataModel σ] (h : Cursor toolArgsCode origin s 0x586) :
    ∃ t, Cursor toolArgsCode origin t (if cond s 5 then 0xa0c else 0x58c) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 5 then 0xa0c else 0x58c)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000586) (jcc_rel32_effect_step 0x100000586 5 0x480) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000586) (jcc_rel32_effect_exact 0x100000586 5 0x480) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0xa0c else pcAt 0x58c) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem x58c [DataModel σ] (h : Binary.Site toolArgsCode s 0x58c)
    (w : DataWritable s (gpr s 5 + (-56#64)) 8) :
    ∃ t, PutBlock s t 0x590 (gpr s 5 + (-56#64)) (gpr s 6) := by
  refine ToolsTrace.putBlock (n := 64) h 0x590 w (gpr s 6)
    (mov_m64_r64_effect_step_data 0x10000058c 0x48 (by decide) 6 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x10000058c 0x48 (by decide) 6 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM64R64Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM64R64Effect]) rfl)

private theorem x590 (h : Cursor toolArgsCode origin s 0x590) :
    ∃ t, Cursor toolArgsCode origin t 0x593 ∧
      gpr t = setReg (gpr s) 10 ((dword s 2).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x593
    (mov_r32_r32_rex_effect_step 0x100000590 0x41 0xd2 (by decide) (by decide))
    (mov_r32_r32_rex_effect_exact 0x100000590 0x41 0xd2 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 10) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 10,.rip]; simp; exact ne) rfl

private theorem x593 (h : Cursor toolArgsCode origin s 0x593) :
    ∃ t, Cursor toolArgsCode origin t 0x597 ∧
      gpr t = setReg (gpr s) 0 (gpr s 6 + (gpr s 10 <<< 0) + 0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x597
    (lea_r64_effect_step 0x100000593 0x4a (by decide) 0 (.sib 6 (some 10) 0 .none) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100000593 0x4a (by decide) 0 (.sib 6 (some 10) 0 .none) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

private theorem x597 [DataModel σ] (h : Binary.Site toolArgsCode s 0x597)
    (w : DataWritable s (gpr s 5 + (-48#64)) 8) :
    ∃ t, PutBlock s t 0x59b (gpr s 5 + (-48#64)) (gpr s 0) := by
  refine ToolsTrace.putBlock (n := 64) h 0x59b w (gpr s 0)
    (mov_m64_r64_effect_step_data 0x100000597 0x48 (by decide) 0 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x100000597 0x48 (by decide) 0 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM64R64Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM64R64Effect]) rfl)

private theorem x59b [DataModel σ] (h : Binary.Site toolArgsCode s 0x59b)
    (w : DataWritable s (gpr s 9 + 0) 1) :
    ∃ t, PutBlock s t 0x59f (gpr s 9 + 0) (0#8) := by
  refine ToolsTrace.putBlock (n := 8) h 0x59f w (0#8)
    (mov_m8_imm8_rex_effect_step_data 0x10000059b 0x41 (by decide) (.base 9 .none) (by decide) (by decide) (by decide) 0x0)
    (mov_m8_imm8_rex_effect_exact_data 0x10000059b 0x41 (by decide) (.base 9 .none) (by decide) (by decide) (by decide) 0x0)
    ⟨h.rip,w⟩ rfl rfl (by rw [movM8Imm8RexEffect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM8Imm8RexEffect]) rfl)

private theorem x59f [DataModel σ] (h : Binary.Site toolArgsCode s 0x59f)
    (w : DataWritable s (gpr s 8 + 0) 1) :
    ∃ t, PutBlock s t 0x5a3 (gpr s 8 + 0) (0#8) := by
  refine ToolsTrace.putBlock (n := 8) h 0x5a3 w (0#8)
    (mov_m8_imm8_rex_effect_step_data 0x10000059f 0x41 (by decide) (.base 8 .none) (by decide) (by decide) (by decide) 0x0)
    (mov_m8_imm8_rex_effect_exact_data 0x10000059f 0x41 (by decide) (.base 8 .none) (by decide) (by decide) (by decide) 0x0)
    ⟨h.rip,w⟩ rfl rfl (by rw [movM8Imm8RexEffect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM8Imm8RexEffect]) rfl)

private theorem x5a3 [DataModel σ] (h : Binary.Site toolArgsCode s 0x5a3)
    (w : DataWritable s (gpr s 1 + 0) 1) :
    ∃ t, PutBlock s t 0x5a6 (gpr s 1 + 0) (0#8) := by
  refine ToolsTrace.putBlock (n := 8) h 0x5a6 w (0#8)
    (mov_m8_imm8_effect_step_data 0x1000005a3 (.base 1 .none) (by decide) (by decide) (by decide) 0x0)
    (mov_m8_imm8_effect_exact_data 0x1000005a3 (.base 1 .none) (by decide) (by decide) (by decide) 0x0)
    ⟨h.rip,w⟩ rfl rfl (by rw [movM8Imm8Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM8Imm8Effect]) rfl)

private theorem x5a6 (h : Cursor toolArgsCode origin s 0x5a6) :
    ∃ t, Cursor toolArgsCode origin t 0x5ac ∧
      gpr t = setReg (gpr s) 11 (3) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x5ac
    (mov_r32_imm32_rex_effect_step 0x1000005a6 0x41 0xbb (by decide) (by decide) 0x3)
    (mov_r32_imm32_rex_effect_exact 0x1000005a6 0x41 0xbb (by decide) (by decide) 0x3)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 11) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 11,.rip]; simp; exact ne) rfl

private theorem x5ac [DataModel σ] (h : Cursor toolArgsCode origin s 0x5ac) (rd : DataReadable s (gpr s 5 + (-60#64)) 4) :
    ∃ t, Cursor toolArgsCode origin t 0x5b0 ∧
      gpr t = setReg (gpr s) 12 ((memLoad s.external (gpr s 5 + (-60#64)) 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x5b0
    (mov_r32_m32_effect_step_data 0x1000005ac 0x44 (by decide) 4 (.base 5 (.d8 0xc4)) (by decide) (by decide) (by decide))
    (mov_r32_m32_effect_exact_data 0x1000005ac 0x44 (by decide) 4 (.base 5 (.d8 0xc4)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 12) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 12,.rip]; simp; exact ne) rfl

private theorem x5b0 (h : Cursor toolArgsCode origin s 0x5b0) :
    ∃ t, Cursor toolArgsCode origin t 0x5b4 ∧
      gpr t = gpr s ∧
      cond t 4 = (dword s 12 == 2) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x5b4
    (cmp_r32_imm8_rex_effect_step 0x1000005b0 0x41 0xfc 0x2 (by decide) (by decide) (by decide))
    (cmp_r32_imm8_rex_effect_exact 0x1000005b0 0x41 0xfc 0x2 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 12) 2 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF]

private theorem x5b4 [DataModel σ] (h : Cursor toolArgsCode origin s 0x5b4) :
    ∃ t, Cursor toolArgsCode origin t (if cond s 4 then 0x5ce else 0x5b6) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 4 then 0x5ce else 0x5b6)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000005b4) (jcc_rel8_effect_step 0x1000005b4 4 0x18) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000005b4) (jcc_rel8_effect_exact 0x1000005b4 4 0x18) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x5ce else pcAt 0x5b6) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem x5b6 (h : Cursor toolArgsCode origin s 0x5b6) :
    ∃ t, Cursor toolArgsCode origin t 0x5ba ∧
      gpr t = gpr s ∧
      cond t 4 = (dword s 12 == 4) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x5ba
    (cmp_r32_imm8_rex_effect_step 0x1000005b6 0x41 0xfc 0x4 (by decide) (by decide) (by decide))
    (cmp_r32_imm8_rex_effect_exact 0x1000005b6 0x41 0xfc 0x4 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 12) 4 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF]

private theorem x5ba [DataModel σ] (h : Cursor toolArgsCode origin s 0x5ba) :
    ∃ t, Cursor toolArgsCode origin t (if cond s 4 then 0x5ce else 0x5bc) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 4 then 0x5ce else 0x5bc)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000005ba) (jcc_rel8_effect_step 0x1000005ba 4 0x12) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000005ba) (jcc_rel8_effect_exact 0x1000005ba 4 0x12) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x5ce else pcAt 0x5bc) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem x5bc (h : Cursor toolArgsCode origin s 0x5bc) :
    ∃ t, Cursor toolArgsCode origin t 0x5be ∧
      gpr t = setReg (gpr s) 7 ((dword s 7 ^^^ dword s 7).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x5be
    (xor_r32_r32_effect_step 0x1000005bc 0xff (by decide))
    (xor_r32_r32_effect_exact 0x1000005bc 0xff (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.flags,.rip]; simp; exact ne) rfl

private theorem x5be (h : Cursor toolArgsCode origin s 0x5be) :
    ∃ t, Cursor toolArgsCode origin t 0x5c2 ∧
      gpr t = gpr s ∧
      cond t 4 = (dword s 12 == 5) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x5c2
    (cmp_r32_imm8_rex_effect_step 0x1000005be 0x41 0xfc 0x5 (by decide) (by decide) (by decide))
    (cmp_r32_imm8_rex_effect_exact 0x1000005be 0x41 0xfc 0x5 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 12) 5 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF]

private theorem x5c2 (h : Cursor toolArgsCode origin s 0x5c2) :
    ∃ t, Cursor toolArgsCode origin t 0x5c6 ∧
      gpr t = setReg (gpr s) 7 (mergeGPR 8 (if cond s 4 then 1 else 0) (gpr s 7)) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x5c6
    (X86Proofs.Lift.StepEffect.atFlags fun c => (setcc_r8_rex_effect_step 0x1000005c2 4 0x40 (by decide) 0xc7 (by decide) c))
    (X86Proofs.Lift.StepExact.atFlags fun c => (setcc_r8_rex_effect_exact 0x1000005c2 4 0x40 (by decide) 0xc7 (by decide) c))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

private theorem x5c6 (h : Cursor toolArgsCode origin s 0x5c6) :
    ∃ t, Cursor toolArgsCode origin t 0x5ce ∧
      gpr t = setReg (gpr s) 11 ((((gpr s 7 <<< 1) + 1).setWidth 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x5ce
    (lea_r32_rex_effect_step 0x1000005c6 0x44 (by decide) 3 (.abs (some 7) 1 0x1) (by decide) (by decide) (by decide))
    (lea_r32_rex_effect_exact 0x1000005c6 0x44 (by decide) 3 (.abs (some 7) 1 0x1) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 11) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 11,.rip]; simp; exact ne) rfl

private theorem x5ce (h : Cursor toolArgsCode origin s 0x5ce) :
    ∃ t, Cursor toolArgsCode origin t 0x5d0 ∧
      gpr t = gpr s ∧
      cond t 4 = (dword s 2 == 0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x5d0
    (test_r32_r32_effect_step 0x1000005ce 0xd2 (by decide))
    (test_r32_r32_effect_exact 0x1000005ce 0xd2 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((dword s 2 &&& dword s 2) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,f,BitVec.and_self]

private theorem x5d0 [DataModel σ] (h : Cursor toolArgsCode origin s 0x5d0) :
    ∃ t, Cursor toolArgsCode origin t (if cond s 4 then 0x613 else 0x5d2) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 4 then 0x613 else 0x5d2)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000005d0) (jcc_rel8_effect_step 0x1000005d0 4 0x41) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000005d0) (jcc_rel8_effect_exact 0x1000005d0 4 0x41) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x613 else pcAt 0x5d2) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem x5d2 [DataModel σ] (h : Cursor toolArgsCode origin s 0x5d2) (rd : DataReadable s (gpr s 6 + 0) 1) :
    ∃ t, Cursor toolArgsCode origin t 0x5d5 ∧
      gpr t = setReg (gpr s) 7 ((memLoad s.external (gpr s 6 + 0) 8).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x5d5
    (movzx_r32_m8_effect_step_data 0x1000005d2 7 (.base 6 .none) (by decide) (by decide) (by decide))
    (movzx_r32_m8_effect_exact_data 0x1000005d2 7 (.base 6 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

private theorem x5d5 (h : Cursor toolArgsCode origin s 0x5d5) :
    ∃ t, Cursor toolArgsCode origin t 0x5dc ∧
      gpr t = setReg (gpr s) 2 (0x100003320) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x5dc
    (lea_r64_effect_step 0x1000005d5 0x48 (by decide) 2 (.rip 0x2d44) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x1000005d5 0x48 (by decide) 2 (.rip 0x2d44) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

private theorem x5dc [DataModel σ] (h : Cursor toolArgsCode origin s 0x5dc) (rd : DataReadable s (gpr s 7 + (gpr s 2 <<< 0) + 0) 1) :
    ∃ t, Cursor toolArgsCode origin t 0x5e0 ∧
      gpr t = gpr s ∧
      cond t 4 = (memLoad s.external (gpr s 7 + (gpr s 2 <<< 0) + 0) 8 == 0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x5e0
    (cmp_m8_imm8_effect_step_data 0x1000005dc (.sib 7 (some 2) 0 .none) (by decide) (by decide) (by decide) 0x0)
    (cmp_m8_imm8_effect_exact_data 0x1000005dc (.sib 7 (some 2) 0 .none) (by decide) (by decide) (by decide) 0x0)
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (memLoad s.external (gpr s 7 + (gpr s 2 <<< 0) + 0) 8) 0 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF]

private theorem x5e0 [DataModel σ] (h : Cursor toolArgsCode origin s 0x5e0) :
    ∃ t, Cursor toolArgsCode origin t (if cond s 4 then 0x606 else 0x5e2) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 4 then 0x606 else 0x5e2)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000005e0) (jcc_rel8_effect_step 0x1000005e0 4 0x24) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000005e0) (jcc_rel8_effect_exact 0x1000005e0 4 0x24) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x606 else pcAt 0x5e2) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem x5e2 (h : Cursor toolArgsCode origin s 0x5e2) :
    ∃ t, Cursor toolArgsCode origin t 0x5e5 ∧
      gpr t = setReg (gpr s) 10 (gpr s 10 - 1) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x5e5
    (dec_r64_effect_step 0x1000005e2 0x49 0xca (by decide) (by decide) (by decide))
    (dec_r64_effect_exact 0x1000005e2 0x49 0xca (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 10) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 10,.flags,.rip]; simp; exact ne) rfl

private theorem x5e5 (h : Cursor toolArgsCode origin s 0x5e5) :
    ∃ t, Cursor toolArgsCode origin t 0x5f0 ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x5f0
    (nop_m_effect_step 0x1000005e5 [0x66, 0x66, 0x2E] (by decide) (by decide) (.sib 0 (some 0) 0 (.d32 0x0)) (by decide) (by decide) (by decide))
    (nop_m_effect_exact 0x1000005e5 [0x66, 0x66, 0x2E] (by decide) (by decide) (.sib 0 (some 0) 0 (.d32 0x0)) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem x5f0 (h : Cursor toolArgsCode origin s 0x5f0) :
    ∃ t, Cursor toolArgsCode origin t 0x5f3 ∧
      gpr t = gpr s ∧
      cond t 4 = (gpr s 10 == 0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x5f3
    (test_r64_r64_effect_step 0x1000005f0 0x4d 0xd2 (by decide) (by decide))
    (test_r64_r64_effect_exact 0x1000005f0 0x4d 0xd2 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((gpr s 10 &&& gpr s 10) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,f,BitVec.and_self]

private theorem x5f3 [DataModel σ] (h : Cursor toolArgsCode origin s 0x5f3) :
    ∃ t, Cursor toolArgsCode origin t (if cond s 4 then 0x60c else 0x5f5) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 4 then 0x60c else 0x5f5)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000005f3) (jcc_rel8_effect_step 0x1000005f3 4 0x17) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000005f3) (jcc_rel8_effect_exact 0x1000005f3 4 0x17) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x60c else pcAt 0x5f5) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem x5f5 (h : Cursor toolArgsCode origin s 0x5f5) :
    ∃ t, Cursor toolArgsCode origin t 0x5f8 ∧
      gpr t = setReg (gpr s) 6 (gpr s 6 + 1) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x5f8
    (inc_r64_effect_step 0x1000005f5 0x48 0xc6 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x1000005f5 0x48 0xc6 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.flags,.rip]; simp; exact ne) rfl

private theorem x5f8 [DataModel σ] (h : Cursor toolArgsCode origin s 0x5f8) (rd : DataReadable s (gpr s 6 + 0) 1) :
    ∃ t, Cursor toolArgsCode origin t 0x5fb ∧
      gpr t = setReg (gpr s) 7 ((memLoad s.external (gpr s 6 + 0) 8).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x5fb
    (movzx_r32_m8_effect_step_data 0x1000005f8 7 (.base 6 .none) (by decide) (by decide) (by decide))
    (movzx_r32_m8_effect_exact_data 0x1000005f8 7 (.base 6 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

private theorem x5fb (h : Cursor toolArgsCode origin s 0x5fb) :
    ∃ t, Cursor toolArgsCode origin t 0x5fe ∧
      gpr t = setReg (gpr s) 10 (gpr s 10 - 1) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x5fe
    (dec_r64_effect_step 0x1000005fb 0x49 0xca (by decide) (by decide) (by decide))
    (dec_r64_effect_exact 0x1000005fb 0x49 0xca (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 10) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 10,.flags,.rip]; simp; exact ne) rfl

private theorem x5fe [DataModel σ] (h : Cursor toolArgsCode origin s 0x5fe) (rd : DataReadable s (gpr s 7 + (gpr s 2 <<< 0) + 0) 1) :
    ∃ t, Cursor toolArgsCode origin t 0x602 ∧
      gpr t = gpr s ∧
      cond t 5 = !(memLoad s.external (gpr s 7 + (gpr s 2 <<< 0) + 0) 8 == 0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x602
    (cmp_m8_imm8_effect_step_data 0x1000005fe (.sib 7 (some 2) 0 .none) (by decide) (by decide) (by decide) 0x0)
    (cmp_m8_imm8_effect_exact_data 0x1000005fe (.sib 7 (some 2) 0 .none) (by decide) (by decide) (by decide) 0x0)
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (memLoad s.external (gpr s 7 + (gpr s 2 <<< 0) + 0) 8) 0 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

private theorem x602 [DataModel σ] (h : Cursor toolArgsCode origin s 0x602) :
    ∃ t, Cursor toolArgsCode origin t (if cond s 5 then 0x5f0 else 0x604) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 5 then 0x5f0 else 0x604)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000602) (jcc_rel8_effect_step 0x100000602 5 0xec) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000602) (jcc_rel8_effect_exact 0x100000602 5 0xec) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0x5f0 else pcAt 0x604) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem x604 [DataModel σ] [StackModel σ] (h : Cursor toolArgsCode origin s 0x604) :
    ∃ t, Cursor toolArgsCode origin t 0x60f ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x60f
    (jmp_rel8_effect_step_data 0x100000604 0x9 (Nat.lt_of_lt_of_le (by decide) h.wide))
    (jmp_rel8_effect_exact_data 0x100000604 0x9 (Nat.lt_of_lt_of_le (by decide) h.wide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem x606 [DataModel σ] (h : Cursor toolArgsCode origin s 0x606) (rd : DataReadable s (gpr s 5 + (-56#64)) 8) :
    ∃ t, Cursor toolArgsCode origin t 0x60a ∧
      gpr t = setReg (gpr s) 6 (memLoad s.external (gpr s 5 + (-56#64)) 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x60a
    (mov_r64_m64_effect_step_data 0x100000606 0x48 (by decide) 6 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x100000606 0x48 (by decide) 6 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

private theorem x60a [DataModel σ] [StackModel σ] (h : Cursor toolArgsCode origin s 0x60a) :
    ∃ t, Cursor toolArgsCode origin t 0x60f ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x60f
    (jmp_rel8_effect_step_data 0x10000060a 0x3 (Nat.lt_of_lt_of_le (by decide) h.wide))
    (jmp_rel8_effect_exact_data 0x10000060a 0x3 (Nat.lt_of_lt_of_le (by decide) h.wide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem x60c (h : Cursor toolArgsCode origin s 0x60c) :
    ∃ t, Cursor toolArgsCode origin t 0x60f ∧
      gpr t = setReg (gpr s) 6 (gpr s 0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x60f
    (mov_r64_r64_effect_step 0x10000060c 0x48 0xc6 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x10000060c 0x48 0xc6 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

private theorem x60f [DataModel σ] (h : Binary.Site toolArgsCode s 0x60f)
    (w : DataWritable s (gpr s 5 + (-56#64)) 8) :
    ∃ t, PutBlock s t 0x613 (gpr s 5 + (-56#64)) (gpr s 6) := by
  refine ToolsTrace.putBlock (n := 64) h 0x613 w (gpr s 6)
    (mov_m64_r64_effect_step_data 0x10000060f 0x48 (by decide) 6 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x10000060f 0x48 (by decide) 6 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM64R64Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM64R64Effect]) rfl)

private theorem x613 [DataModel σ] (h : Cursor toolArgsCode origin s 0x613) (rd : DataReadable s (gpr s 5 + (-56#64)) 8) :
    ∃ t, Cursor toolArgsCode origin t 0x617 ∧
      gpr t = setReg (gpr s) 2 (memLoad s.external (gpr s 5 + (-56#64)) 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x617
    (mov_r64_m64_effect_step_data 0x100000613 0x48 (by decide) 2 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x100000613 0x48 (by decide) 2 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

private theorem x617 (h : Cursor toolArgsCode origin s 0x617) :
    ∃ t, Cursor toolArgsCode origin t 0x61a ∧
      gpr t = setReg (gpr s) 13 ((dword s 13 ^^^ dword s 13).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x61a
    (xor_r32_r32_rex_effect_step 0x100000617 0x45 0xed (by decide) (by decide))
    (xor_r32_r32_rex_effect_exact 0x100000617 0x45 0xed (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 13) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 13,.flags,.rip]; simp; exact ne) rfl

private theorem x61a (h : Cursor toolArgsCode origin s 0x61a) :
    ∃ t, Cursor toolArgsCode origin t 0x61d ∧
      gpr t = gpr s ∧
      cond t 4 = (gpr s 2 == gpr s 0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x61d
    (cmp_r64_r64_effect_step 0x10000061a 0x48 0xc2 (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x10000061a 0x48 0xc2 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (gpr s 2) (gpr s 0) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF]

private theorem x61d [DataModel σ] (h : Cursor toolArgsCode origin s 0x61d) :
    ∃ t, Cursor toolArgsCode origin t (if cond s 4 then 0xa0c else 0x623) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 4 then 0xa0c else 0x623)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000061d) (jcc_rel32_effect_step 0x10000061d 4 0x3e9) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000061d) (jcc_rel32_effect_exact 0x10000061d 4 0x3e9) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0xa0c else pcAt 0x623) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem x623 [DataModel σ] (h : Binary.Site toolArgsCode s 0x623)
    (w : DataWritable s (gpr s 5 + (-104#64)) 8) :
    ∃ t, PutBlock s t 0x627 (gpr s 5 + (-104#64)) (gpr s 8) := by
  refine ToolsTrace.putBlock (n := 64) h 0x627 w (gpr s 8)
    (mov_m64_r64_effect_step_data 0x100000623 0x4c (by decide) 0 (.base 5 (.d8 0x98)) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x100000623 0x4c (by decide) 0 (.base 5 (.d8 0x98)) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM64R64Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM64R64Effect]) rfl)

private theorem x627 [DataModel σ] (h : Binary.Site toolArgsCode s 0x627)
    (w : DataWritable s (gpr s 5 + (-112#64)) 8) :
    ∃ t, PutBlock s t 0x62b (gpr s 5 + (-112#64)) (gpr s 9) := by
  refine ToolsTrace.putBlock (n := 64) h 0x62b w (gpr s 9)
    (mov_m64_r64_effect_step_data 0x100000627 0x4c (by decide) 1 (.base 5 (.d8 0x90)) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x100000627 0x4c (by decide) 1 (.base 5 (.d8 0x90)) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM64R64Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM64R64Effect]) rfl)

private theorem x62b [DataModel σ] (h : Cursor toolArgsCode origin s 0x62b) (rd : DataReadable s (gpr s 2 + 0) 1) :
    ∃ t, Cursor toolArgsCode origin t 0x62e ∧
      gpr t = gpr s ∧
      cond t 5 = !(memLoad s.external (gpr s 2 + 0) 8 == 123) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x62e
    (cmp_m8_imm8_effect_step_data 0x10000062b (.base 2 .none) (by decide) (by decide) (by decide) 0x7b)
    (cmp_m8_imm8_effect_exact_data 0x10000062b (.base 2 .none) (by decide) (by decide) (by decide) 0x7b)
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (memLoad s.external (gpr s 2 + 0) 8) 123 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

private theorem x62e [DataModel σ] (h : Cursor toolArgsCode origin s 0x62e) :
    ∃ t, Cursor toolArgsCode origin t (if cond s 5 then 0xa0c else 0x634) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 5 then 0xa0c else 0x634)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000062e) (jcc_rel32_effect_step 0x10000062e 5 0x3d8) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000062e) (jcc_rel32_effect_exact 0x10000062e 5 0x3d8) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0xa0c else pcAt 0x634) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem x634 (h : Cursor toolArgsCode origin s 0x634) :
    ∃ t, Cursor toolArgsCode origin t 0x637 ∧
      gpr t = setReg (gpr s) 2 (gpr s 2 + 1) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x637
    (inc_r64_effect_step 0x100000634 0x48 0xc2 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x100000634 0x48 0xc2 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.flags,.rip]; simp; exact ne) rfl

private theorem x637 [DataModel σ] (h : Binary.Site toolArgsCode s 0x637)
    (w : DataWritable s (gpr s 5 + (-56#64)) 8) :
    ∃ t, PutBlock s t 0x63b (gpr s 5 + (-56#64)) (gpr s 2) := by
  refine ToolsTrace.putBlock (n := 64) h 0x63b w (gpr s 2)
    (mov_m64_r64_effect_step_data 0x100000637 0x48 (by decide) 2 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x100000637 0x48 (by decide) 2 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM64R64Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM64R64Effect]) rfl)

private theorem x63b (h : Cursor toolArgsCode origin s 0x63b) :
    ∃ t, Cursor toolArgsCode origin t 0x63f ∧
      gpr t = gpr s ∧
      cond t 4 = (dword s 12 == 5) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x63f
    (cmp_r32_imm8_rex_effect_step 0x10000063b 0x41 0xfc 0x5 (by decide) (by decide) (by decide))
    (cmp_r32_imm8_rex_effect_exact 0x10000063b 0x41 0xfc 0x5 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 12) 5 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF]

private theorem x63f (h : Cursor toolArgsCode origin s 0x63f) :
    ∃ t, Cursor toolArgsCode origin t 0x646 ∧
      gpr t = setReg (gpr s) 0 (0x100003096) ∧
      cond t 4 = cond s 4 := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x646
    (lea_r64_effect_step 0x10000063f 0x48 (by decide) 0 (.rip 0x2a50) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x10000063f 0x48 (by decide) 0 (.rip 0x2a50) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · refine written (t := t) (s := s) (d := 0) e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl
  · have f : CoreTransfer.status t = CoreTransfer.status s :=
      e.agrees.agree .flags (by change _ ∉ [Component.reg 0,.rip]; decide) rfl
    rw [CoreTransfer.cond,CoreTransfer.cond,f]

private theorem x646 (h : Cursor toolArgsCode origin s 0x646) :
    ∃ t, Cursor toolArgsCode origin t 0x64d ∧
      gpr t = setReg (gpr s) 2 (0x1000031a5) ∧
      cond t 4 = cond s 4 := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x64d
    (lea_r64_effect_step 0x100000646 0x48 (by decide) 2 (.rip 0x2b58) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100000646 0x48 (by decide) 2 (.rip 0x2b58) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · refine written (t := t) (s := s) (d := 2) e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl
  · have f : CoreTransfer.status t = CoreTransfer.status s :=
      e.agrees.agree .flags (by change _ ∉ [Component.reg 2,.rip]; decide) rfl
    rw [CoreTransfer.cond,CoreTransfer.cond,f]

private theorem x64d (h : Cursor toolArgsCode origin s 0x64d) :
    ∃ t, Cursor toolArgsCode origin t 0x651 ∧
      gpr t = setReg (gpr s) 2 (if cond s 4 then gpr s 0 else gpr s 2) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x651
    (X86Proofs.Lift.StepEffect.atFlags fun c => (cmov_r64_r64_effect_step 0x10000064d 4 0x48 (by decide) 0xd0 (by decide) c))
    (X86Proofs.Lift.StepExact.atFlags fun c => (cmov_r64_r64_effect_exact 0x10000064d 4 0x48 (by decide) 0xd0 (by decide) c))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

private theorem x651 [DataModel σ] (h : Binary.Site toolArgsCode s 0x651)
    (w : DataWritable s (gpr s 5 + (-120#64)) 8) :
    ∃ t, PutBlock s t 0x655 (gpr s 5 + (-120#64)) (gpr s 2) := by
  refine ToolsTrace.putBlock (n := 64) h 0x655 w (gpr s 2)
    (mov_m64_r64_effect_step_data 0x100000651 0x48 (by decide) 2 (.base 5 (.d8 0x88)) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x100000651 0x48 (by decide) 2 (.base 5 (.d8 0x88)) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM64R64Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM64R64Effect]) rfl)

private theorem x655 (h : Cursor toolArgsCode origin s 0x655) :
    ∃ t, Cursor toolArgsCode origin t 0x658 ∧
      gpr t = setReg (gpr s) 15 ((dword s 15 ^^^ dword s 15).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x658
    (xor_r32_r32_rex_effect_step 0x100000655 0x45 0xff (by decide) (by decide))
    (xor_r32_r32_rex_effect_exact 0x100000655 0x45 0xff (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 15) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 15,.flags,.rip]; simp; exact ne) rfl

private theorem x658 (h : Cursor toolArgsCode origin s 0x658) :
    ∃ t, Cursor toolArgsCode origin t 0x65f ∧
      gpr t = setReg (gpr s) 3 (0x10000c0c0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x65f
    (lea_r64_effect_step 0x100000658 0x48 (by decide) 3 (.rip 0xba61) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100000658 0x48 (by decide) 3 (.rip 0xba61) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 3) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 3,.rip]; simp; exact ne) rfl

private theorem x65f [DataModel σ] (h : Binary.Site toolArgsCode s 0x65f)
    (w : DataWritable s (gpr s 5 + (-96#64)) 8) :
    ∃ t, PutBlock s t 0x663 (gpr s 5 + (-96#64)) (gpr s 1) := by
  refine ToolsTrace.putBlock (n := 64) h 0x663 w (gpr s 1)
    (mov_m64_r64_effect_step_data 0x10000065f 0x48 (by decide) 1 (.base 5 (.d8 0xa0)) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x10000065f 0x48 (by decide) 1 (.base 5 (.d8 0xa0)) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM64R64Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM64R64Effect]) rfl)

private theorem x663 [DataModel σ] (h : Binary.Site toolArgsCode s 0x663)
    (w : DataWritable s (gpr s 5 + (-64#64)) 4) :
    ∃ t, PutBlock s t 0x667 (gpr s 5 + (-64#64)) (dword s 11) := by
  refine ToolsTrace.putBlock (n := 32) h 0x667 w (dword s 11)
    (mov_m32_r32_effect_step_data 0x100000663 0x44 (by decide) 3 (.base 5 (.d8 0xc0)) (by decide) (by decide) (by decide))
    (mov_m32_r32_effect_exact_data 0x100000663 0x44 (by decide) 3 (.base 5 (.d8 0xc0)) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM32R32Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM32R32Effect]) rfl)

private theorem x667 (h : Cursor toolArgsCode origin s 0x667) :
    ∃ t, Cursor toolArgsCode origin t 0x670 ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x670
    (nop_m_effect_step 0x100000667 [0x66] (by decide) (by decide) (.sib 0 (some 0) 0 (.d32 0x0)) (by decide) (by decide) (by decide))
    (nop_m_effect_exact 0x100000667 [0x66] (by decide) (by decide) (.sib 0 (some 0) 0 (.d32 0x0)) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem x670 (h : Cursor toolArgsCode origin s 0x670) :
    ∃ t, Cursor toolArgsCode origin t 0x673 ∧
      gpr t = gpr s ∧
      cond t 4 = (dword s 15 == (dword s 11)) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x673
    (cmp_r32_r32_rex_effect_step 0x100000670 0x45 0xdf (by decide) (by decide))
    (cmp_r32_r32_rex_effect_exact 0x100000670 0x45 0xdf (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 15) (dword s 11) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF]

private theorem x673 [DataModel σ] (h : Cursor toolArgsCode origin s 0x673) :
    ∃ t, Cursor toolArgsCode origin t (if cond s 4 then 0x9a8 else 0x679) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 4 then 0x9a8 else 0x679)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000673) (jcc_rel32_effect_step 0x100000673 4 0x32f) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000673) (jcc_rel32_effect_exact 0x100000673 4 0x32f) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x9a8 else pcAt 0x679) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem x679 (h : Cursor toolArgsCode origin s 0x679) :
    ∃ t, Cursor toolArgsCode origin t 0x67c ∧
      gpr t = gpr s ∧
      cond t 4 = (dword s 15 == 0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x67c
    (test_r32_r32_rex_effect_step 0x100000679 0x45 0xff (by decide) (by decide))
    (test_r32_r32_rex_effect_exact 0x100000679 0x45 0xff (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((dword s 15 &&& dword s 15) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,f,BitVec.and_self]

private theorem x67c [DataModel σ] (h : Cursor toolArgsCode origin s 0x67c) :
    ∃ t, Cursor toolArgsCode origin t (if cond s 4 then 0x69f else 0x67e) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 4 then 0x69f else 0x67e)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000067c) (jcc_rel8_effect_step 0x10000067c 4 0x21) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000067c) (jcc_rel8_effect_exact 0x10000067c 4 0x21) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x69f else pcAt 0x67e) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem x67e [DataModel σ] (h : Cursor toolArgsCode origin s 0x67e) (rd : DataReadable s (gpr s 5 + (-56#64)) 8) :
    ∃ t, Cursor toolArgsCode origin t 0x682 ∧
      gpr t = setReg (gpr s) 0 (memLoad s.external (gpr s 5 + (-56#64)) 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x682
    (mov_r64_m64_effect_step_data 0x10000067e 0x48 (by decide) 0 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x10000067e 0x48 (by decide) 0 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

private theorem x682 (h : Cursor toolArgsCode origin s 0x682) :
    ∃ t, Cursor toolArgsCode origin t 0x685 ∧
      gpr t = setReg (gpr s) 13 ((dword s 13 ^^^ dword s 13).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x685
    (xor_r32_r32_rex_effect_step 0x100000682 0x45 0xed (by decide) (by decide))
    (xor_r32_r32_rex_effect_exact 0x100000682 0x45 0xed (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 13) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 13,.flags,.rip]; simp; exact ne) rfl

private theorem x685 [DataModel σ] (h : Cursor toolArgsCode origin s 0x685) (rd : DataReadable s (gpr s 5 + (-48#64)) 8) :
    ∃ t, Cursor toolArgsCode origin t 0x689 ∧
      gpr t = gpr s ∧
      cond t 4 = (gpr s 0 == memLoad s.external (gpr s 5 + (-48#64)) 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x689
    (cmp_r64_m64_effect_step_data 0x100000685 0x48 (by decide) 0 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))
    (cmp_r64_m64_effect_exact_data 0x100000685 0x48 (by decide) 0 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (gpr s 0) (memLoad s.external (gpr s 5 + (-48#64)) 64) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF]

private theorem x689 [DataModel σ] (h : Cursor toolArgsCode origin s 0x689) :
    ∃ t, Cursor toolArgsCode origin t (if cond s 4 then 0xa0c else 0x68f) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 4 then 0xa0c else 0x68f)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000689) (jcc_rel32_effect_step 0x100000689 4 0x37d) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000689) (jcc_rel32_effect_exact 0x100000689 4 0x37d) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0xa0c else pcAt 0x68f) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem x68f [DataModel σ] (h : Cursor toolArgsCode origin s 0x68f) (rd : DataReadable s (gpr s 0 + 0) 1) :
    ∃ t, Cursor toolArgsCode origin t 0x692 ∧
      gpr t = gpr s ∧
      cond t 5 = !(memLoad s.external (gpr s 0 + 0) 8 == 44) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x692
    (cmp_m8_imm8_effect_step_data 0x10000068f (.base 0 .none) (by decide) (by decide) (by decide) 0x2c)
    (cmp_m8_imm8_effect_exact_data 0x10000068f (.base 0 .none) (by decide) (by decide) (by decide) 0x2c)
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (memLoad s.external (gpr s 0 + 0) 8) 44 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

private theorem x692 [DataModel σ] (h : Cursor toolArgsCode origin s 0x692) :
    ∃ t, Cursor toolArgsCode origin t (if cond s 5 then 0xa0c else 0x698) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 5 then 0xa0c else 0x698)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000692) (jcc_rel32_effect_step 0x100000692 5 0x374) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000692) (jcc_rel32_effect_exact 0x100000692 5 0x374) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0xa0c else pcAt 0x698) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem x698 (h : Cursor toolArgsCode origin s 0x698) :
    ∃ t, Cursor toolArgsCode origin t 0x69b ∧
      gpr t = setReg (gpr s) 0 (gpr s 0 + 1) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x69b
    (inc_r64_effect_step 0x100000698 0x48 0xc0 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x100000698 0x48 0xc0 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

private theorem x69b [DataModel σ] (h : Binary.Site toolArgsCode s 0x69b)
    (w : DataWritable s (gpr s 5 + (-56#64)) 8) :
    ∃ t, PutBlock s t 0x69f (gpr s 5 + (-56#64)) (gpr s 0) := by
  refine ToolsTrace.putBlock (n := 64) h 0x69f w (gpr s 0)
    (mov_m64_r64_effect_step_data 0x10000069b 0x48 (by decide) 0 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x10000069b 0x48 (by decide) 0 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM64R64Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM64R64Effect]) rfl)

private theorem x69f (h : Cursor toolArgsCode origin s 0x69f) :
    ∃ t, Cursor toolArgsCode origin t 0x6a3 ∧
      gpr t = setReg (gpr s) 7 (gpr s 5 + (-56#64)) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x6a3
    (lea_r64_effect_step 0x10000069f 0x48 (by decide) 7 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x10000069f 0x48 (by decide) 7 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

private theorem x6a3 (h : Cursor toolArgsCode origin s 0x6a3) :
    ∃ t, Cursor toolArgsCode origin t 0x6a6 ∧
      gpr t = setReg (gpr s) 6 (gpr s 3) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x6a6
    (mov_r64_r64_effect_step 0x1000006a3 0x48 0xde (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x1000006a3 0x48 0xde (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

private theorem x6ab (h : Cursor toolArgsCode origin s 0x6ab) :
    ∃ t, Cursor toolArgsCode origin t 0x6ae ∧
      gpr t = setReg (gpr s) 13 ((dword s 13 ^^^ dword s 13).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x6ae
    (xor_r32_r32_rex_effect_step 0x1000006ab 0x45 0xed (by decide) (by decide))
    (xor_r32_r32_rex_effect_exact 0x1000006ab 0x45 0xed (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 13) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 13,.flags,.rip]; simp; exact ne) rfl

private theorem x6ae (h : Cursor toolArgsCode origin s 0x6ae) :
    ∃ t, Cursor toolArgsCode origin t 0x6b0 ∧
      gpr t = gpr s ∧
      cond t 4 = (dword s 0 == 0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x6b0
    (test_r32_r32_effect_step 0x1000006ae 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x1000006ae 0xc0 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((dword s 0 &&& dword s 0) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,f,BitVec.and_self]

private theorem x6b0 [DataModel σ] (h : Cursor toolArgsCode origin s 0x6b0) :
    ∃ t, Cursor toolArgsCode origin t (if cond s 4 then 0xa0c else 0x6b6) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 4 then 0xa0c else 0x6b6)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000006b0) (jcc_rel32_effect_step 0x1000006b0 4 0x356) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000006b0) (jcc_rel32_effect_exact 0x1000006b0 4 0x356) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0xa0c else pcAt 0x6b6) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem x6b6 [DataModel σ] (h : Cursor toolArgsCode origin s 0x6b6) (rd : DataReadable s (gpr s 5 + (-56#64)) 8) :
    ∃ t, Cursor toolArgsCode origin t 0x6ba ∧
      gpr t = setReg (gpr s) 0 (memLoad s.external (gpr s 5 + (-56#64)) 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x6ba
    (mov_r64_m64_effect_step_data 0x1000006b6 0x48 (by decide) 0 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x1000006b6 0x48 (by decide) 0 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

private theorem x6ba [DataModel σ] (h : Cursor toolArgsCode origin s 0x6ba) (rd : DataReadable s (gpr s 5 + (-48#64)) 8) :
    ∃ t, Cursor toolArgsCode origin t 0x6be ∧
      gpr t = gpr s ∧
      cond t 4 = (gpr s 0 == memLoad s.external (gpr s 5 + (-48#64)) 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x6be
    (cmp_r64_m64_effect_step_data 0x1000006ba 0x48 (by decide) 0 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))
    (cmp_r64_m64_effect_exact_data 0x1000006ba 0x48 (by decide) 0 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (gpr s 0) (memLoad s.external (gpr s 5 + (-48#64)) 64) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF]

private theorem x6be [DataModel σ] (h : Cursor toolArgsCode origin s 0x6be) :
    ∃ t, Cursor toolArgsCode origin t (if cond s 4 then 0xa0c else 0x6c4) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 4 then 0xa0c else 0x6c4)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000006be) (jcc_rel32_effect_step 0x1000006be 4 0x348) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000006be) (jcc_rel32_effect_exact 0x1000006be 4 0x348) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0xa0c else pcAt 0x6c4) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem x6c4 [DataModel σ] (h : Cursor toolArgsCode origin s 0x6c4) (rd : DataReadable s (gpr s 0 + 0) 1) :
    ∃ t, Cursor toolArgsCode origin t 0x6c7 ∧
      gpr t = gpr s ∧
      cond t 5 = !(memLoad s.external (gpr s 0 + 0) 8 == 58) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x6c7
    (cmp_m8_imm8_effect_step_data 0x1000006c4 (.base 0 .none) (by decide) (by decide) (by decide) 0x3a)
    (cmp_m8_imm8_effect_exact_data 0x1000006c4 (.base 0 .none) (by decide) (by decide) (by decide) 0x3a)
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (memLoad s.external (gpr s 0 + 0) 8) 58 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

private theorem x6c7 [DataModel σ] (h : Cursor toolArgsCode origin s 0x6c7) :
    ∃ t, Cursor toolArgsCode origin t (if cond s 5 then 0xa0c else 0x6cd) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 5 then 0xa0c else 0x6cd)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000006c7) (jcc_rel32_effect_step 0x1000006c7 5 0x33f) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000006c7) (jcc_rel32_effect_exact 0x1000006c7 5 0x33f) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0xa0c else pcAt 0x6cd) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem x6cd (h : Cursor toolArgsCode origin s 0x6cd) :
    ∃ t, Cursor toolArgsCode origin t 0x6d0 ∧
      gpr t = setReg (gpr s) 0 (gpr s 0 + 1) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x6d0
    (inc_r64_effect_step 0x1000006cd 0x48 0xc0 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x1000006cd 0x48 0xc0 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

private theorem x6d0 [DataModel σ] (h : Binary.Site toolArgsCode s 0x6d0)
    (w : DataWritable s (gpr s 5 + (-56#64)) 8) :
    ∃ t, PutBlock s t 0x6d4 (gpr s 5 + (-56#64)) (gpr s 0) := by
  refine ToolsTrace.putBlock (n := 64) h 0x6d4 w (gpr s 0)
    (mov_m64_r64_effect_step_data 0x1000006d0 0x48 (by decide) 0 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x1000006d0 0x48 (by decide) 0 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM64R64Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM64R64Effect]) rfl)

private theorem x6d4 (h : Cursor toolArgsCode origin s 0x6d4) :
    ∃ t, Cursor toolArgsCode origin t 0x6d7 ∧
      gpr t = setReg (gpr s) 7 (gpr s 3) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x6d7
    (mov_r64_r64_effect_step 0x1000006d4 0x48 0xdf (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x1000006d4 0x48 0xdf (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

private theorem x6d7 [DataModel σ] (h : Cursor toolArgsCode origin s 0x6d7) (rd : DataReadable s (gpr s 5 + (-120#64)) 8) :
    ∃ t, Cursor toolArgsCode origin t 0x6db ∧
      gpr t = setReg (gpr s) 6 (memLoad s.external (gpr s 5 + (-120#64)) 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x6db
    (mov_r64_m64_effect_step_data 0x1000006d7 0x48 (by decide) 6 (.base 5 (.d8 0x88)) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x1000006d7 0x48 (by decide) 6 (.base 5 (.d8 0x88)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

private theorem x6e0 (h : Cursor toolArgsCode origin s 0x6e0) :
    ∃ t, Cursor toolArgsCode origin t 0x6e3 ∧
      gpr t = setReg (gpr s) 14 ((dword s 0).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x6e3
    (mov_r32_r32_rex_effect_step 0x1000006e0 0x41 0xc6 (by decide) (by decide))
    (mov_r32_r32_rex_effect_exact 0x1000006e0 0x41 0xc6 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 14) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 14,.rip]; simp; exact ne) rfl

private theorem x6e3 (h : Cursor toolArgsCode origin s 0x6e3) :
    ∃ t, Cursor toolArgsCode origin t 0x6e5 ∧
      gpr t = gpr s ∧
      cond t 4 = (dword s 0 == 0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x6e5
    (test_r32_r32_effect_step 0x1000006e3 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x1000006e3 0xc0 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((dword s 0 &&& dword s 0) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,f,BitVec.and_self]

private theorem x6e5 [DataModel σ] (h : Cursor toolArgsCode origin s 0x6e5) :
    ∃ t, Cursor toolArgsCode origin t (if cond s 4 then 0x76e else 0x6eb) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 4 then 0x76e else 0x6eb)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000006e5) (jcc_rel32_effect_step 0x1000006e5 4 0x83) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000006e5) (jcc_rel32_effect_exact 0x1000006e5 4 0x83) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x76e else pcAt 0x6eb) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem x6eb (h : Cursor toolArgsCode origin s 0x6eb) :
    ∃ t, Cursor toolArgsCode origin t 0x6ef ∧
      gpr t = gpr s ∧
      cond t 4 = (dword s 12 == 4) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x6ef
    (cmp_r32_imm8_rex_effect_step 0x1000006eb 0x41 0xfc 0x4 (by decide) (by decide) (by decide))
    (cmp_r32_imm8_rex_effect_exact 0x1000006eb 0x41 0xfc 0x4 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 12) 4 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF]

private theorem x6ef [DataModel σ] (h : Cursor toolArgsCode origin s 0x6ef) :
    ∃ t, Cursor toolArgsCode origin t (if cond s 4 then 0x710 else 0x6f1) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 4 then 0x710 else 0x6f1)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000006ef) (jcc_rel8_effect_step 0x1000006ef 4 0x1f) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000006ef) (jcc_rel8_effect_exact 0x1000006ef 4 0x1f) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x710 else pcAt 0x6f1) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem x6f1 (h : Cursor toolArgsCode origin s 0x6f1) :
    ∃ t, Cursor toolArgsCode origin t 0x6f5 ∧
      gpr t = gpr s ∧
      cond t 5 = !(dword s 12 == 2) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x6f5
    (cmp_r32_imm8_rex_effect_step 0x1000006f1 0x41 0xfc 0x2 (by decide) (by decide) (by decide))
    (cmp_r32_imm8_rex_effect_exact 0x1000006f1 0x41 0xfc 0x2 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 12) 2 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

private theorem x6f5 [DataModel σ] (h : Cursor toolArgsCode origin s 0x6f5) :
    ∃ t, Cursor toolArgsCode origin t (if cond s 5 then 0x723 else 0x6f7) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 5 then 0x723 else 0x6f7)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000006f5) (jcc_rel8_effect_step 0x1000006f5 5 0x2c) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000006f5) (jcc_rel8_effect_exact 0x1000006f5 5 0x2c) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0x723 else pcAt 0x6f7) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem x6f7 (h : Cursor toolArgsCode origin s 0x6f7) :
    ∃ t, Cursor toolArgsCode origin t 0x6fa ∧
      gpr t = setReg (gpr s) 7 (gpr s 3) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x6fa
    (mov_r64_r64_effect_step 0x1000006f7 0x48 0xdf (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x1000006f7 0x48 0xdf (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

private theorem x6fa (h : Cursor toolArgsCode origin s 0x6fa) :
    ∃ t, Cursor toolArgsCode origin t 0x701 ∧
      gpr t = setReg (gpr s) 6 (0x1000030fd) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x701
    (lea_r64_effect_step 0x1000006fa 0x48 (by decide) 6 (.rip 0x29fc) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x1000006fa 0x48 (by decide) 6 (.rip 0x29fc) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

private theorem x710 (h : Cursor toolArgsCode origin s 0x710) :
    ∃ t, Cursor toolArgsCode origin t 0x713 ∧
      gpr t = setReg (gpr s) 7 (gpr s 3) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x713
    (mov_r64_r64_effect_step 0x100000710 0x48 0xdf (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100000710 0x48 0xdf (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

private theorem x713 (h : Cursor toolArgsCode origin s 0x713) :
    ∃ t, Cursor toolArgsCode origin t 0x71a ∧
      gpr t = setReg (gpr s) 6 (0x1000032c3) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x71a
    (lea_r64_effect_step 0x100000713 0x48 (by decide) 6 (.rip 0x2ba9) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100000713 0x48 (by decide) 6 (.rip 0x2ba9) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

private theorem x729 (h : Cursor toolArgsCode origin s 0x729) :
    ∃ t, Cursor toolArgsCode origin t 0x72c ∧
      gpr t = setReg (gpr s) 7 (gpr s 3) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x72c
    (mov_r64_r64_effect_step 0x100000729 0x48 0xdf (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100000729 0x48 0xdf (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

private theorem x72c (h : Cursor toolArgsCode origin s 0x72c) :
    ∃ t, Cursor toolArgsCode origin t 0x733 ∧
      gpr t = setReg (gpr s) 6 (0x1000030d1) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x733
    (lea_r64_effect_step 0x10000072c 0x48 (by decide) 6 (.rip 0x299e) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x10000072c 0x48 (by decide) 6 (.rip 0x299e) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

private theorem x706 (h : Cursor toolArgsCode origin s 0x706) :
    ∃ t, Cursor toolArgsCode origin t 0x708 ∧
      gpr t = gpr s ∧
      cond t 4 = (dword s 0 == 0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x708
    (test_r32_r32_effect_step 0x100000706 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x100000706 0xc0 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((dword s 0 &&& dword s 0) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,f,BitVec.and_self]

private theorem x708 [DataModel σ] (h : Cursor toolArgsCode origin s 0x708) :
    ∃ t, Cursor toolArgsCode origin t (if cond s 4 then 0x73c else 0x70a) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 4 then 0x73c else 0x70a)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000708) (jcc_rel8_effect_step 0x100000708 4 0x32) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000708) (jcc_rel8_effect_exact 0x100000708 4 0x32) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x73c else pcAt 0x70a) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem x70a (h : Cursor toolArgsCode origin s 0x70a) :
    ∃ t, Cursor toolArgsCode origin t 0x70e ∧
      gpr t = gpr s ∧
      cond t 5 = !(dword s 12 == 4) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x70e
    (cmp_r32_imm8_rex_effect_step 0x10000070a 0x41 0xfc 0x4 (by decide) (by decide) (by decide))
    (cmp_r32_imm8_rex_effect_exact 0x10000070a 0x41 0xfc 0x4 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 12) 4 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

private theorem x70e [DataModel σ] (h : Cursor toolArgsCode origin s 0x70e) :
    ∃ t, Cursor toolArgsCode origin t (if cond s 5 then 0x723 else 0x710) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 5 then 0x723 else 0x710)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000070e) (jcc_rel8_effect_step 0x10000070e 5 0x13) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000070e) (jcc_rel8_effect_exact 0x10000070e 5 0x13) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0x723 else pcAt 0x710) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem x71f (h : Cursor toolArgsCode origin s 0x71f) :
    ∃ t, Cursor toolArgsCode origin t 0x721 ∧
      gpr t = gpr s ∧
      cond t 4 = (dword s 0 == 0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x721
    (test_r32_r32_effect_step 0x10000071f 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x10000071f 0xc0 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((dword s 0 &&& dword s 0) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,f,BitVec.and_self]

private theorem x721 [DataModel σ] (h : Cursor toolArgsCode origin s 0x721) :
    ∃ t, Cursor toolArgsCode origin t (if cond s 4 then 0x73c else 0x723) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 4 then 0x73c else 0x723)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000721) (jcc_rel8_effect_step 0x100000721 4 0x19) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000721) (jcc_rel8_effect_exact 0x100000721 4 0x19) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x73c else pcAt 0x723) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem x723 (h : Cursor toolArgsCode origin s 0x723) :
    ∃ t, Cursor toolArgsCode origin t 0x727 ∧
      gpr t = gpr s ∧
      cond t 5 = !(dword s 12 == 5) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x727
    (cmp_r32_imm8_rex_effect_step 0x100000723 0x41 0xfc 0x5 (by decide) (by decide) (by decide))
    (cmp_r32_imm8_rex_effect_exact 0x100000723 0x41 0xfc 0x5 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 12) 5 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

private theorem x727 [DataModel σ] (h : Cursor toolArgsCode origin s 0x727) :
    ∃ t, Cursor toolArgsCode origin t (if cond s 5 then 0x778 else 0x729) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 5 then 0x778 else 0x729)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000727) (jcc_rel8_effect_step 0x100000727 5 0x4f) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000727) (jcc_rel8_effect_exact 0x100000727 5 0x4f) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0x778 else pcAt 0x729) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem x738 (h : Cursor toolArgsCode origin s 0x738) :
    ∃ t, Cursor toolArgsCode origin t 0x73a ∧
      gpr t = gpr s ∧
      cond t 5 = !(dword s 0 == 0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x73a
    (test_r32_r32_effect_step 0x100000738 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x100000738 0xc0 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((dword s 0 &&& dword s 0) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_5,f,BitVec.and_self]

private theorem x73a [DataModel σ] (h : Cursor toolArgsCode origin s 0x73a) :
    ∃ t, Cursor toolArgsCode origin t (if cond s 5 then 0x778 else 0x73c) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 5 then 0x778 else 0x73c)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000073a) (jcc_rel8_effect_step 0x10000073a 5 0x3c) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000073a) (jcc_rel8_effect_exact 0x10000073a 5 0x3c) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0x778 else pcAt 0x73c) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem x73c (h : Cursor toolArgsCode origin s 0x73c) :
    ∃ t, Cursor toolArgsCode origin t 0x741 ∧
      gpr t = setReg (gpr s) 3 (2) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x741
    (mov_r32_imm32_effect_step 0x10000073c 0xbb (by decide) 0x2)
    (mov_r32_imm32_effect_exact 0x10000073c 0xbb (by decide) 0x2)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 3) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 3,.rip]; simp; exact ne) rfl

private theorem x741 (h : Cursor toolArgsCode origin s 0x741) :
    ∃ t, Cursor toolArgsCode origin t 0x744 ∧
      gpr t = gpr s ∧
      cond t 5 = !((dword s 3 &&& dword s 15) == 0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x744
    (test_r32_r32_rex_effect_step 0x100000741 0x44 0xfb (by decide) (by decide))
    (test_r32_r32_rex_effect_exact 0x100000741 0x44 0xfb (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((dword s 3 &&& dword s 15) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_5,f]

private theorem x744 [DataModel σ] (h : Cursor toolArgsCode origin s 0x744) :
    ∃ t, Cursor toolArgsCode origin t (if cond s 5 then 0x778 else 0x746) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 5 then 0x778 else 0x746)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000744) (jcc_rel8_effect_step 0x100000744 5 0x32) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000744) (jcc_rel8_effect_exact 0x100000744 5 0x32) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0x778 else pcAt 0x746) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem x746 (h : Cursor toolArgsCode origin s 0x746) :
    ∃ t, Cursor toolArgsCode origin t 0x749 ∧
      gpr t = setReg (gpr s) 3 ((dword s 3 ||| dword s 15).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x749
    (or_r32_r32_rex_effect_step 0x100000746 0x44 0xfb (by decide) (by decide))
    (or_r32_r32_rex_effect_exact 0x100000746 0x44 0xfb (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 3) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 3,.flags,.rip]; simp; exact ne) rfl

private theorem x749 (h : Cursor toolArgsCode origin s 0x749) :
    ∃ t, Cursor toolArgsCode origin t 0x74d ∧
      gpr t = gpr s ∧
      cond t 4 = (dword s 12 == 5) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x74d
    (cmp_r32_imm8_rex_effect_step 0x100000749 0x41 0xfc 0x5 (by decide) (by decide) (by decide))
    (cmp_r32_imm8_rex_effect_exact 0x100000749 0x41 0xfc 0x5 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 12) 5 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF]

private theorem x74d [DataModel σ] (h : Cursor toolArgsCode origin s 0x74d) :
    ∃ t, Cursor toolArgsCode origin t (if cond s 4 then 0x79e else 0x74f) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 4 then 0x79e else 0x74f)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000074d) (jcc_rel8_effect_step 0x10000074d 4 0x4f) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000074d) (jcc_rel8_effect_exact 0x10000074d 4 0x4f) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x79e else pcAt 0x74f) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem x74f (h : Cursor toolArgsCode origin s 0x74f) :
    ∃ t, Cursor toolArgsCode origin t 0x752 ∧
      gpr t = gpr s ∧
      cond t 4 = (dword s 14 == 0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x752
    (test_r32_r32_rex_effect_step 0x10000074f 0x45 0xf6 (by decide) (by decide))
    (test_r32_r32_rex_effect_exact 0x10000074f 0x45 0xf6 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((dword s 14 &&& dword s 14) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,f,BitVec.and_self]

private theorem x752 [DataModel σ] (h : Cursor toolArgsCode origin s 0x752) :
    ∃ t, Cursor toolArgsCode origin t (if cond s 4 then 0x79e else 0x754) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 4 then 0x79e else 0x754)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000752) (jcc_rel8_effect_step 0x100000752 4 0x4a) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000752) (jcc_rel8_effect_exact 0x100000752 4 0x4a) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x79e else pcAt 0x754) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem x754 (h : Cursor toolArgsCode origin s 0x754) :
    ∃ t, Cursor toolArgsCode origin t 0x758 ∧
      gpr t = setReg (gpr s) 7 (gpr s 5 + (-56#64)) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x758
    (lea_r64_effect_step 0x100000754 0x48 (by decide) 7 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100000754 0x48 (by decide) 7 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

private theorem x758 [DataModel σ] (h : Cursor toolArgsCode origin s 0x758) (rd : DataReadable s (gpr s 5 + (-112#64)) 8) :
    ∃ t, Cursor toolArgsCode origin t 0x75c ∧
      gpr t = setReg (gpr s) 6 (memLoad s.external (gpr s 5 + (-112#64)) 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x75c
    (mov_r64_m64_effect_step_data 0x100000758 0x48 (by decide) 6 (.base 5 (.d8 0x90)) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x100000758 0x48 (by decide) 6 (.base 5 (.d8 0x90)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

private theorem x761 (h : Cursor toolArgsCode origin s 0x761) :
    ∃ t, Cursor toolArgsCode origin t 0x763 ∧
      gpr t = gpr s ∧
      cond t 4 = (dword s 0 == 0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x763
    (test_r32_r32_effect_step 0x100000761 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x100000761 0xc0 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((dword s 0 &&& dword s 0) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,f,BitVec.and_self]

private theorem x763 [DataModel σ] (h : Cursor toolArgsCode origin s 0x763) :
    ∃ t, Cursor toolArgsCode origin t (if cond s 4 then 0x992 else 0x769) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 4 then 0x992 else 0x769)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000763) (jcc_rel32_effect_step 0x100000763 4 0x229) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000763) (jcc_rel32_effect_exact 0x100000763 4 0x229) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x992 else pcAt 0x769) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem x769 (h : Cursor toolArgsCode origin s 0x769) :
    ∃ t, Cursor toolArgsCode origin t 0x76c ∧
      gpr t = setReg (gpr s) 12 (mergeGPR 8 1 (gpr s 12)) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x76c
    (mov_r8_imm8_rex_effect_step 0x100000769 0x41 (by decide) 0xb4 (by decide) 0x1)
    (mov_r8_imm8_rex_effect_exact 0x100000769 0x41 (by decide) 0xb4 (by decide) 0x1)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 12) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 12,.rip]; simp; exact ne) rfl

private theorem x76c [DataModel σ] [StackModel σ] (h : Cursor toolArgsCode origin s 0x76c) :
    ∃ t, Cursor toolArgsCode origin t 0x77e ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x77e
    (jmp_rel8_effect_step_data 0x10000076c 0x10 (Nat.lt_of_lt_of_le (by decide) h.wide))
    (jmp_rel8_effect_exact_data 0x10000076c 0x10 (Nat.lt_of_lt_of_le (by decide) h.wide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem x76e (h : Cursor toolArgsCode origin s 0x76e) :
    ∃ t, Cursor toolArgsCode origin t 0x773 ∧
      gpr t = setReg (gpr s) 3 (1) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x773
    (mov_r32_imm32_effect_step 0x10000076e 0xbb (by decide) 0x1)
    (mov_r32_imm32_effect_exact 0x10000076e 0xbb (by decide) 0x1)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 3) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 3,.rip]; simp; exact ne) rfl

private theorem x773 (h : Cursor toolArgsCode origin s 0x773) :
    ∃ t, Cursor toolArgsCode origin t 0x776 ∧
      gpr t = gpr s ∧
      cond t 4 = ((dword s 3 &&& dword s 15) == 0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x776
    (test_r32_r32_rex_effect_step 0x100000773 0x44 0xfb (by decide) (by decide))
    (test_r32_r32_rex_effect_exact 0x100000773 0x44 0xfb (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((dword s 3 &&& dword s 15) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,f]

private theorem x776 [DataModel σ] (h : Cursor toolArgsCode origin s 0x776) :
    ∃ t, Cursor toolArgsCode origin t (if cond s 4 then 0x746 else 0x778) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 4 then 0x746 else 0x778)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000776) (jcc_rel8_effect_step 0x100000776 4 0xce) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000776) (jcc_rel8_effect_exact 0x100000776 4 0xce) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x746 else pcAt 0x778) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem x778 (h : Cursor toolArgsCode origin s 0x778) :
    ∃ t, Cursor toolArgsCode origin t 0x77b ∧
      gpr t = setReg (gpr s) 12 ((dword s 12 ^^^ dword s 12).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x77b
    (xor_r32_r32_rex_effect_step 0x100000778 0x45 0xe4 (by decide) (by decide))
    (xor_r32_r32_rex_effect_exact 0x100000778 0x45 0xe4 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 12) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 12,.flags,.rip]; simp; exact ne) rfl

private theorem x77b (h : Cursor toolArgsCode origin s 0x77b) :
    ∃ t, Cursor toolArgsCode origin t 0x77e ∧
      gpr t = setReg (gpr s) 3 ((dword s 15).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x77e
    (mov_r32_r32_rex_effect_step 0x10000077b 0x44 0xfb (by decide) (by decide))
    (mov_r32_r32_rex_effect_exact 0x10000077b 0x44 0xfb (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 3) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 3,.rip]; simp; exact ne) rfl

private theorem x77e (h : Cursor toolArgsCode origin s 0x77e) :
    ∃ t, Cursor toolArgsCode origin t 0x781 ∧
      gpr t = setReg (gpr s) 15 ((dword s 3).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x781
    (mov_r32_r32_rex_effect_step 0x10000077e 0x41 0xdf (by decide) (by decide))
    (mov_r32_r32_rex_effect_exact 0x10000077e 0x41 0xdf (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 15) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 15,.rip]; simp; exact ne) rfl

private theorem x781 (h : Cursor toolArgsCode origin s 0x781) :
    ∃ t, Cursor toolArgsCode origin t 0x784 ∧
      gpr t = gpr s ∧
      cond t 5 = !(octet s 12 == 0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x784
    (test_r8_r8_rex_effect_step 0x100000781 0x45 0xe4 (by decide) (by decide))
    (test_r8_r8_rex_effect_exact 0x100000781 0x45 0xe4 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((octet s 12 &&& octet s 12) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_5,f,BitVec.and_self]

private theorem x784 [DataModel σ] (h : Cursor toolArgsCode origin s 0x784) (rd : DataReadable s (gpr s 5 + (-60#64)) 4) :
    ∃ t, Cursor toolArgsCode origin t 0x788 ∧
      gpr t = setReg (gpr s) 12 ((memLoad s.external (gpr s 5 + (-60#64)) 32).setWidth 64) ∧
      cond t 5 = cond s 5 := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x788
    (mov_r32_m32_effect_step_data 0x100000784 0x44 (by decide) 4 (.base 5 (.d8 0xc4)) (by decide) (by decide) (by decide))
    (mov_r32_m32_effect_exact_data 0x100000784 0x44 (by decide) 4 (.base 5 (.d8 0xc4)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · refine written (t := t) (s := s) (d := 12) e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 12,.rip]; simp; exact ne) rfl
  · have f : CoreTransfer.status t = CoreTransfer.status s :=
      e.agrees.agree .flags (by change _ ∉ [Component.reg 12,.rip]; decide) rfl
    rw [CoreTransfer.cond,CoreTransfer.cond,f]

private theorem x788 [DataModel σ] (h : Cursor toolArgsCode origin s 0x788) (rd : DataReadable s (gpr s 5 + (-64#64)) 4) :
    ∃ t, Cursor toolArgsCode origin t 0x78c ∧
      gpr t = setReg (gpr s) 11 ((memLoad s.external (gpr s 5 + (-64#64)) 32).setWidth 64) ∧
      cond t 5 = cond s 5 := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x78c
    (mov_r32_m32_effect_step_data 0x100000788 0x44 (by decide) 3 (.base 5 (.d8 0xc0)) (by decide) (by decide) (by decide))
    (mov_r32_m32_effect_exact_data 0x100000788 0x44 (by decide) 3 (.base 5 (.d8 0xc0)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · refine written (t := t) (s := s) (d := 11) e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 11,.rip]; simp; exact ne) rfl
  · have f : CoreTransfer.status t = CoreTransfer.status s :=
      e.agrees.agree .flags (by change _ ∉ [Component.reg 11,.rip]; decide) rfl
    rw [CoreTransfer.cond,CoreTransfer.cond,f]

private theorem x78c (h : Cursor toolArgsCode origin s 0x78c) :
    ∃ t, Cursor toolArgsCode origin t 0x793 ∧
      gpr t = setReg (gpr s) 3 (0x10000c0c0) ∧
      cond t 5 = cond s 5 := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x793
    (lea_r64_effect_step 0x10000078c 0x48 (by decide) 3 (.rip 0xb92d) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x10000078c 0x48 (by decide) 3 (.rip 0xb92d) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · refine written (t := t) (s := s) (d := 3) e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 3,.rip]; simp; exact ne) rfl
  · have f : CoreTransfer.status t = CoreTransfer.status s :=
      e.agrees.agree .flags (by change _ ∉ [Component.reg 3,.rip]; decide) rfl
    rw [CoreTransfer.cond,CoreTransfer.cond,f]

private theorem x793 [DataModel σ] (h : Cursor toolArgsCode origin s 0x793) :
    ∃ t, Cursor toolArgsCode origin t (if cond s 5 then 0x670 else 0x799) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 5 then 0x670 else 0x799)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000793) (jcc_rel32_effect_step 0x100000793 5 0xfffffed7) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000793) (jcc_rel32_effect_exact 0x100000793 5 0xfffffed7) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0x670 else pcAt 0x799) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem x799 [DataModel σ] [StackModel σ] (h : Cursor toolArgsCode origin s 0x799) :
    ∃ t, Cursor toolArgsCode origin t 0xa0c ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xa0c
    (jmp_rel32_effect_step_data 0x100000799 0x26e (Nat.lt_of_lt_of_le (by decide) h.wide))
    (jmp_rel32_effect_exact_data 0x100000799 0x26e (Nat.lt_of_lt_of_le (by decide) h.wide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem x79e (h : Cursor toolArgsCode origin s 0x79e) :
    ∃ t, Cursor toolArgsCode origin t 0x7a2 ∧
      gpr t = setReg (gpr s) 7 (gpr s 5 + (-56#64)) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x7a2
    (lea_r64_effect_step 0x10000079e 0x48 (by decide) 7 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x10000079e 0x48 (by decide) 7 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

private theorem x7a2 (h : Cursor toolArgsCode origin s 0x7a2) :
    ∃ t, Cursor toolArgsCode origin t 0x7a9 ∧
      gpr t = setReg (gpr s) 6 (0x10000c0c0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x7a9
    (lea_r64_effect_step 0x1000007a2 0x48 (by decide) 6 (.rip 0xb917) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x1000007a2 0x48 (by decide) 6 (.rip 0xb917) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

private theorem x7ae (h : Cursor toolArgsCode origin s 0x7ae) :
    ∃ t, Cursor toolArgsCode origin t 0x7b1 ∧
      gpr t = setReg (gpr s) 12 ((dword s 12 ^^^ dword s 12).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x7b1
    (xor_r32_r32_rex_effect_step 0x1000007ae 0x45 0xe4 (by decide) (by decide))
    (xor_r32_r32_rex_effect_exact 0x1000007ae 0x45 0xe4 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 12) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 12,.flags,.rip]; simp; exact ne) rfl

private theorem x7b1 (h : Cursor toolArgsCode origin s 0x7b1) :
    ∃ t, Cursor toolArgsCode origin t 0x7b3 ∧
      gpr t = gpr s ∧
      cond t 4 = (dword s 0 == 0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x7b3
    (test_r32_r32_effect_step 0x1000007b1 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x1000007b1 0xc0 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((dword s 0 &&& dword s 0) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,f,BitVec.and_self]

private theorem x7b3 [DataModel σ] (h : Cursor toolArgsCode origin s 0x7b3) :
    ∃ t, Cursor toolArgsCode origin t (if cond s 4 then 0x77e else 0x7b5) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 4 then 0x77e else 0x7b5)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000007b3) (jcc_rel8_effect_step 0x1000007b3 4 0xc9) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000007b3) (jcc_rel8_effect_exact 0x1000007b3 4 0xc9) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x77e else pcAt 0x7b5) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem x7b5 (h : Cursor toolArgsCode origin s 0x7b5) :
    ∃ t, Cursor toolArgsCode origin t 0x7b8 ∧
      gpr t = gpr s ∧
      cond t 5 = !(dword s 14 == 0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x7b8
    (test_r32_r32_rex_effect_step 0x1000007b5 0x45 0xf6 (by decide) (by decide))
    (test_r32_r32_rex_effect_exact 0x1000007b5 0x45 0xf6 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((dword s 14 &&& dword s 14) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_5,f,BitVec.and_self]

private theorem x7b8 [DataModel σ] (h : Cursor toolArgsCode origin s 0x7b8) (rd : DataReadable s (gpr s 5 + (-96#64)) 8) :
    ∃ t, Cursor toolArgsCode origin t 0x7bc ∧
      gpr t = setReg (gpr s) 0 (memLoad s.external (gpr s 5 + (-96#64)) 64) ∧
      cond t 5 = cond s 5 := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x7bc
    (mov_r64_m64_effect_step_data 0x1000007b8 0x48 (by decide) 0 (.base 5 (.d8 0xa0)) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x1000007b8 0x48 (by decide) 0 (.base 5 (.d8 0xa0)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · refine written (t := t) (s := s) (d := 0) e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl
  · have f : CoreTransfer.status t = CoreTransfer.status s :=
      e.agrees.agree .flags (by change _ ∉ [Component.reg 0,.rip]; decide) rfl
    rw [CoreTransfer.cond,CoreTransfer.cond,f]

private theorem x7bc [DataModel σ] (h : Cursor toolArgsCode origin s 0x7bc) (rd : DataReadable s (gpr s 5 + (-104#64)) 8) :
    ∃ t, Cursor toolArgsCode origin t 0x7c1 ∧
      gpr t = setReg (gpr s) 0 (if cond s 5 then memLoad s.external (gpr s 5 + (-104#64)) 64 else gpr s 0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x7c1
    (X86Proofs.Lift.StepEffect.atFlags fun c => (cmov_r64_m64_effect_step_data 0x1000007bc 5 0x48 (by decide) 0 (.base 5 (.d8 0x98)) (by decide) (by decide) (by decide) c))
    (X86Proofs.Lift.StepExact.atFlags fun c => (cmov_r64_m64_effect_exact_data 0x1000007bc 5 0x48 (by decide) 0 (.base 5 (.d8 0x98)) (by decide) (by decide) (by decide) c))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

private theorem x9a8 [DataModel σ] (h : Cursor toolArgsCode origin s 0x9a8) (rd : DataReadable s (gpr s 5 + (-56#64)) 8) :
    ∃ t, Cursor toolArgsCode origin t 0x9ac ∧
      gpr t = setReg (gpr s) 1 (memLoad s.external (gpr s 5 + (-56#64)) 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x9ac
    (mov_r64_m64_effect_step_data 0x1000009a8 0x48 (by decide) 1 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x1000009a8 0x48 (by decide) 1 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

private theorem x9ac [DataModel σ] (h : Cursor toolArgsCode origin s 0x9ac) (rd : DataReadable s (gpr s 5 + (-48#64)) 8) :
    ∃ t, Cursor toolArgsCode origin t 0x9b0 ∧
      gpr t = setReg (gpr s) 0 (memLoad s.external (gpr s 5 + (-48#64)) 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x9b0
    (mov_r64_m64_effect_step_data 0x1000009ac 0x48 (by decide) 0 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x1000009ac 0x48 (by decide) 0 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

private theorem x9b0 (h : Cursor toolArgsCode origin s 0x9b0) :
    ∃ t, Cursor toolArgsCode origin t 0x9b3 ∧
      gpr t = setReg (gpr s) 13 ((dword s 13 ^^^ dword s 13).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x9b3
    (xor_r32_r32_rex_effect_step 0x1000009b0 0x45 0xed (by decide) (by decide))
    (xor_r32_r32_rex_effect_exact 0x1000009b0 0x45 0xed (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 13) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 13,.flags,.rip]; simp; exact ne) rfl

private theorem x9b3 (h : Cursor toolArgsCode origin s 0x9b3) :
    ∃ t, Cursor toolArgsCode origin t 0x9b6 ∧
      gpr t = gpr s ∧
      cond t 4 = (gpr s 1 == gpr s 0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x9b6
    (cmp_r64_r64_effect_step 0x1000009b3 0x48 0xc1 (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x1000009b3 0x48 0xc1 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (gpr s 1) (gpr s 0) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF]

private theorem x9b6 [DataModel σ] (h : Cursor toolArgsCode origin s 0x9b6) :
    ∃ t, Cursor toolArgsCode origin t (if cond s 4 then 0xa0c else 0x9b8) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 4 then 0xa0c else 0x9b8)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000009b6) (jcc_rel8_effect_step 0x1000009b6 4 0x54) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000009b6) (jcc_rel8_effect_exact 0x1000009b6 4 0x54) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0xa0c else pcAt 0x9b8) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem x9b8 [DataModel σ] (h : Cursor toolArgsCode origin s 0x9b8) (rd : DataReadable s (gpr s 1 + 0) 1) :
    ∃ t, Cursor toolArgsCode origin t 0x9bb ∧
      gpr t = gpr s ∧
      cond t 5 = !(memLoad s.external (gpr s 1 + 0) 8 == 125) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x9bb
    (cmp_m8_imm8_effect_step_data 0x1000009b8 (.base 1 .none) (by decide) (by decide) (by decide) 0x7d)
    (cmp_m8_imm8_effect_exact_data 0x1000009b8 (.base 1 .none) (by decide) (by decide) (by decide) 0x7d)
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (memLoad s.external (gpr s 1 + 0) 8) 125 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

private theorem x9bb [DataModel σ] (h : Cursor toolArgsCode origin s 0x9bb) :
    ∃ t, Cursor toolArgsCode origin t (if cond s 5 then 0xa0c else 0x9bd) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 5 then 0xa0c else 0x9bd)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000009bb) (jcc_rel8_effect_step 0x1000009bb 5 0x4f) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000009bb) (jcc_rel8_effect_exact 0x1000009bb 5 0x4f) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0xa0c else pcAt 0x9bd) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem x9bd (h : Cursor toolArgsCode origin s 0x9bd) :
    ∃ t, Cursor toolArgsCode origin t 0x9c1 ∧
      gpr t = setReg (gpr s) 2 (gpr s 1 + 1) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x9c1
    (lea_r64_effect_step 0x1000009bd 0x48 (by decide) 2 (.base 1 (.d8 0x1)) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x1000009bd 0x48 (by decide) 2 (.base 1 (.d8 0x1)) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

private theorem x9c1 [DataModel σ] (h : Binary.Site toolArgsCode s 0x9c1)
    (w : DataWritable s (gpr s 5 + (-56#64)) 8) :
    ∃ t, PutBlock s t 0x9c5 (gpr s 5 + (-56#64)) (gpr s 2) := by
  refine ToolsTrace.putBlock (n := 64) h 0x9c5 w (gpr s 2)
    (mov_m64_r64_effect_step_data 0x1000009c1 0x48 (by decide) 2 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x1000009c1 0x48 (by decide) 2 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM64R64Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM64R64Effect]) rfl)

private theorem x9c5 (h : Cursor toolArgsCode origin s 0x9c5) :
    ∃ t, Cursor toolArgsCode origin t 0x9c8 ∧
      gpr t = gpr s ∧
      cond t 3 = !decide ((gpr s 2).toNat < (gpr s 0).toNat) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x9c8
    (cmp_r64_r64_effect_step 0x1000009c5 0x48 0xc2 (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x1000009c5 0x48 0xc2 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (gpr s 2) (gpr s 0) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_3,f,Refine.cmpSpec_CF]

private theorem x9c8 [DataModel σ] (h : Cursor toolArgsCode origin s 0x9c8) :
    ∃ t, Cursor toolArgsCode origin t (if cond s 3 then 0xa01 else 0x9ca) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 3 then 0xa01 else 0x9ca)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000009c8) (jcc_rel8_effect_step 0x1000009c8 3 0x37) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000009c8) (jcc_rel8_effect_exact 0x1000009c8 3 0x37) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 3 then pcAt 0xa01 else pcAt 0x9ca) = _; cases cond s 3 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem x9ca [DataModel σ] (h : Cursor toolArgsCode origin s 0x9ca) (rd : DataReadable s (gpr s 2 + 0) 1) :
    ∃ t, Cursor toolArgsCode origin t 0x9cd ∧
      gpr t = setReg (gpr s) 6 ((memLoad s.external (gpr s 2 + 0) 8).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x9cd
    (movzx_r32_m8_effect_step_data 0x1000009ca 6 (.base 2 .none) (by decide) (by decide) (by decide))
    (movzx_r32_m8_effect_exact_data 0x1000009ca 6 (.base 2 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

private theorem x9cd (h : Cursor toolArgsCode origin s 0x9cd) :
    ∃ t, Cursor toolArgsCode origin t 0x9d4 ∧
      gpr t = setReg (gpr s) 2 (0x100003320) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x9d4
    (lea_r64_effect_step 0x1000009cd 0x48 (by decide) 2 (.rip 0x294c) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x1000009cd 0x48 (by decide) 2 (.rip 0x294c) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

private theorem x9d4 [DataModel σ] (h : Cursor toolArgsCode origin s 0x9d4) (rd : DataReadable s (gpr s 6 + (gpr s 2 <<< 0) + 0) 1) :
    ∃ t, Cursor toolArgsCode origin t 0x9d8 ∧
      gpr t = gpr s ∧
      cond t 4 = (memLoad s.external (gpr s 6 + (gpr s 2 <<< 0) + 0) 8 == 0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x9d8
    (cmp_m8_imm8_effect_step_data 0x1000009d4 (.sib 6 (some 2) 0 .none) (by decide) (by decide) (by decide) 0x0)
    (cmp_m8_imm8_effect_exact_data 0x1000009d4 (.sib 6 (some 2) 0 .none) (by decide) (by decide) (by decide) 0x0)
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (memLoad s.external (gpr s 6 + (gpr s 2 <<< 0) + 0) 8) 0 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF]

private theorem x9d8 [DataModel σ] (h : Cursor toolArgsCode origin s 0x9d8) :
    ∃ t, Cursor toolArgsCode origin t (if cond s 4 then 0x9f4 else 0x9da) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 4 then 0x9f4 else 0x9da)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000009d8) (jcc_rel8_effect_step 0x1000009d8 4 0x1a) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000009d8) (jcc_rel8_effect_exact 0x1000009d8 4 0x1a) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x9f4 else pcAt 0x9da) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem x9da (h : Cursor toolArgsCode origin s 0x9da) :
    ∃ t, Cursor toolArgsCode origin t 0x9de ∧
      gpr t = setReg (gpr s) 1 (gpr s 1 + 2) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x9de
    (add_r64_imm8_effect_step 0x1000009da 0x48 0xc1 0x2 (by decide) (by decide) (by decide))
    (add_r64_imm8_effect_exact 0x1000009da 0x48 0xc1 0x2 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl

private theorem x9de (h : Cursor toolArgsCode origin s 0x9de) :
    ∃ t, Cursor toolArgsCode origin t 0x9e1 ∧
      gpr t = gpr s ∧
      cond t 4 = (gpr s 1 == gpr s 0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x9e1
    (cmp_r64_r64_effect_step 0x1000009de 0x48 0xc1 (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x1000009de 0x48 0xc1 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (gpr s 1) (gpr s 0) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF]

private theorem x9e1 [DataModel σ] (h : Cursor toolArgsCode origin s 0x9e1) :
    ∃ t, Cursor toolArgsCode origin t (if cond s 4 then 0x9fa else 0x9e3) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 4 then 0x9fa else 0x9e3)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000009e1) (jcc_rel8_effect_step 0x1000009e1 4 0x17) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000009e1) (jcc_rel8_effect_exact 0x1000009e1 4 0x17) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x9fa else pcAt 0x9e3) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem x9e3 [DataModel σ] (h : Cursor toolArgsCode origin s 0x9e3) (rd : DataReadable s (gpr s 1 + 0) 1) :
    ∃ t, Cursor toolArgsCode origin t 0x9e6 ∧
      gpr t = setReg (gpr s) 6 ((memLoad s.external (gpr s 1 + 0) 8).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x9e6
    (movzx_r32_m8_effect_step_data 0x1000009e3 6 (.base 1 .none) (by decide) (by decide) (by decide))
    (movzx_r32_m8_effect_exact_data 0x1000009e3 6 (.base 1 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

private theorem x9e6 (h : Cursor toolArgsCode origin s 0x9e6) :
    ∃ t, Cursor toolArgsCode origin t 0x9e9 ∧
      gpr t = setReg (gpr s) 1 (gpr s 1 + 1) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x9e9
    (inc_r64_effect_step 0x1000009e6 0x48 0xc1 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x1000009e6 0x48 0xc1 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl

private theorem x9e9 [DataModel σ] (h : Cursor toolArgsCode origin s 0x9e9) (rd : DataReadable s (gpr s 6 + (gpr s 2 <<< 0) + 0) 1) :
    ∃ t, Cursor toolArgsCode origin t 0x9ed ∧
      gpr t = gpr s ∧
      cond t 5 = !(memLoad s.external (gpr s 6 + (gpr s 2 <<< 0) + 0) 8 == 0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x9ed
    (cmp_m8_imm8_effect_step_data 0x1000009e9 (.sib 6 (some 2) 0 .none) (by decide) (by decide) (by decide) 0x0)
    (cmp_m8_imm8_effect_exact_data 0x1000009e9 (.sib 6 (some 2) 0 .none) (by decide) (by decide) (by decide) 0x0)
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (memLoad s.external (gpr s 6 + (gpr s 2 <<< 0) + 0) 8) 0 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

private theorem x9ed [DataModel σ] (h : Cursor toolArgsCode origin s 0x9ed) :
    ∃ t, Cursor toolArgsCode origin t (if cond s 5 then 0x9de else 0x9ef) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 5 then 0x9de else 0x9ef)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000009ed) (jcc_rel8_effect_step 0x1000009ed 5 0xef) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000009ed) (jcc_rel8_effect_exact 0x1000009ed 5 0xef) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0x9de else pcAt 0x9ef) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem x9ef (h : Cursor toolArgsCode origin s 0x9ef) :
    ∃ t, Cursor toolArgsCode origin t 0x9f2 ∧
      gpr t = setReg (gpr s) 1 (gpr s 1 - 1) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x9f2
    (dec_r64_effect_step 0x1000009ef 0x48 0xc9 (by decide) (by decide) (by decide))
    (dec_r64_effect_exact 0x1000009ef 0x48 0xc9 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl

private theorem x9f2 [DataModel σ] [StackModel σ] (h : Cursor toolArgsCode origin s 0x9f2) :
    ∃ t, Cursor toolArgsCode origin t 0x9fd ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x9fd
    (jmp_rel8_effect_step_data 0x1000009f2 0x9 (Nat.lt_of_lt_of_le (by decide) h.wide))
    (jmp_rel8_effect_exact_data 0x1000009f2 0x9 (Nat.lt_of_lt_of_le (by decide) h.wide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem x9f4 [DataModel σ] (h : Cursor toolArgsCode origin s 0x9f4) (rd : DataReadable s (gpr s 5 + (-56#64)) 8) :
    ∃ t, Cursor toolArgsCode origin t 0x9f8 ∧
      gpr t = setReg (gpr s) 1 (memLoad s.external (gpr s 5 + (-56#64)) 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x9f8
    (mov_r64_m64_effect_step_data 0x1000009f4 0x48 (by decide) 1 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x1000009f4 0x48 (by decide) 1 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

private theorem x9f8 [DataModel σ] [StackModel σ] (h : Cursor toolArgsCode origin s 0x9f8) :
    ∃ t, Cursor toolArgsCode origin t 0x9fd ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x9fd
    (jmp_rel8_effect_step_data 0x1000009f8 0x3 (Nat.lt_of_lt_of_le (by decide) h.wide))
    (jmp_rel8_effect_exact_data 0x1000009f8 0x3 (Nat.lt_of_lt_of_le (by decide) h.wide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem x9fa (h : Cursor toolArgsCode origin s 0x9fa) :
    ∃ t, Cursor toolArgsCode origin t 0x9fd ∧
      gpr t = setReg (gpr s) 1 (gpr s 0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x9fd
    (mov_r64_r64_effect_step 0x1000009fa 0x48 0xc1 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x1000009fa 0x48 0xc1 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

private theorem x9fd [DataModel σ] (h : Binary.Site toolArgsCode s 0x9fd)
    (w : DataWritable s (gpr s 5 + (-56#64)) 8) :
    ∃ t, PutBlock s t 0xa01 (gpr s 5 + (-56#64)) (gpr s 1) := by
  refine ToolsTrace.putBlock (n := 64) h 0xa01 w (gpr s 1)
    (mov_m64_r64_effect_step_data 0x1000009fd 0x48 (by decide) 1 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x1000009fd 0x48 (by decide) 1 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM64R64Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM64R64Effect]) rfl)

private theorem xa01 (h : Cursor toolArgsCode origin s 0xa01) :
    ∃ t, Cursor toolArgsCode origin t 0xa04 ∧
      gpr t = setReg (gpr s) 13 ((dword s 13 ^^^ dword s 13).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xa04
    (xor_r32_r32_rex_effect_step 0x100000a01 0x45 0xed (by decide) (by decide))
    (xor_r32_r32_rex_effect_exact 0x100000a01 0x45 0xed (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 13) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 13,.flags,.rip]; simp; exact ne) rfl

private theorem xa04 [DataModel σ] (h : Cursor toolArgsCode origin s 0xa04) (rd : DataReadable s (gpr s 5 + (-56#64)) 8) :
    ∃ t, Cursor toolArgsCode origin t 0xa08 ∧
      gpr t = gpr s ∧
      cond t 4 = (memLoad s.external (gpr s 5 + (-56#64)) 64 == gpr s 0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xa08
    (cmp_m64_r64_effect_step_data 0x100000a04 0x48 (by decide) 0 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))
    (cmp_m64_r64_effect_exact_data 0x100000a04 0x48 (by decide) 0 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (memLoad s.external (gpr s 5 + (-56#64)) 64) (gpr s 0) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF]

private theorem xa08 (h : Cursor toolArgsCode origin s 0xa08) :
    ∃ t, Cursor toolArgsCode origin t 0xa0c ∧
      gpr t = setReg (gpr s) 13 (mergeGPR 8 (if cond s 4 then 1 else 0) (gpr s 13)) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xa0c
    (X86Proofs.Lift.StepEffect.atFlags fun c => (setcc_r8_rex_effect_step 0x100000a08 4 0x41 (by decide) 0xc5 (by decide) c))
    (X86Proofs.Lift.StepExact.atFlags fun c => (setcc_r8_rex_effect_exact 0x100000a08 4 0x41 (by decide) 0xc5 (by decide) c))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 13) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 13,.rip]; simp; exact ne) rfl

variable {after : σ} {verdict : Word}
variable {c : Region} {i j k : Nat}
variable [DataModel σ]

private theorem toolSave [StackModel σ] (layout : SavedLayout toolArgsCode s) (start : Binary.Site toolArgsCode s 0x440) :
    ∃ t, TracedSaving toolArgsCode s t 0x44d 6 ∧ gpr t 5 = slotSP s 1 := by
  have p : TracedSaving toolArgsCode s s 0x440 0 := ⟨start,.nil _,rfl,rfl,fun _ _ _ => rfl⟩
  obtain ⟨a,pa,_⟩ := TracedSaving.pushSlot layout p (by decide) rfl 0x441 1
    (push_r64_effect_step_data 0x100000440 0x55 (by decide))
    (push_r64_effect_exact_data 0x100000440 0x55 (by decide)) rfl rfl rfl
  obtain ⟨b,pb,gb⟩ := x441 pa.toSite.tracked
  have p1 := pa.setBP pb gb
  obtain ⟨t2,p2,bp2⟩ := TracedSaving.pushSlot layout p1 (by decide)
    (p1.keep _ (by decide) (by decide)) 0x446 2
    (push_r64_rex_effect_step_data 0x100000444 0x41 0x57 (by decide) (by decide))
    (push_r64_rex_effect_exact_data 0x100000444 0x41 0x57 (by decide) (by decide)) rfl rfl rfl
  obtain ⟨t3,p3,bp3⟩ := TracedSaving.pushSlot layout p2 (by decide)
    (p2.keep _ (by decide) (by decide)) 0x448 2
    (push_r64_rex_effect_step_data 0x100000446 0x41 0x56 (by decide) (by decide))
    (push_r64_rex_effect_exact_data 0x100000446 0x41 0x56 (by decide) (by decide)) rfl rfl rfl
  obtain ⟨t4,p4,bp4⟩ := TracedSaving.pushSlot layout p3 (by decide)
    (p3.keep _ (by decide) (by decide)) 0x44a 2
    (push_r64_rex_effect_step_data 0x100000448 0x41 0x55 (by decide) (by decide))
    (push_r64_rex_effect_exact_data 0x100000448 0x41 0x55 (by decide) (by decide)) rfl rfl rfl
  obtain ⟨t5,p5,bp5⟩ := TracedSaving.pushSlot layout p4 (by decide)
    (p4.keep _ (by decide) (by decide)) 0x44c 2
    (push_r64_rex_effect_step_data 0x10000044a 0x41 0x54 (by decide) (by decide))
    (push_r64_rex_effect_exact_data 0x10000044a 0x41 0x54 (by decide) (by decide)) rfl rfl rfl
  obtain ⟨t6,p6,bp6⟩ := TracedSaving.pushSlot layout p5 (by decide)
    (p5.keep _ (by decide) (by decide)) 0x44d 1
    (push_r64_effect_step_data 0x10000044c 0x53 (by decide))
    (push_r64_effect_exact_data 0x10000044c 0x53 (by decide)) rfl rfl rfl
  refine ⟨t6,p6,?_⟩
  rw [bp6,bp5,bp4,bp3,bp2,gb]; exact pa.sp

private theorem toolRestore [StackModel σ] (layout : ReturnLayout s after)
    (p6 : TracedRestoring toolArgsCode s t 0xa16 6 after verdict) : ∃ u, TracedReturned toolArgsCode s u after verdict := by
  obtain ⟨t5,p5⟩ := TracedRestoring.popSlot layout p6 (by decide) 0xa17 1
    (pop_r64_effect_step_data 0x100000a16 0x5b (by decide) (by decide))
    (pop_r64_effect_exact_data 0x100000a16 0x5b (by decide)) rfl rfl rfl
  obtain ⟨t4,p4⟩ := TracedRestoring.popSlot layout p5 (by decide) 0xa19 2
    (pop_r64_rex_effect_step_data 0x100000a17 0x41 0x5c (by decide) (by decide) (by decide))
    (pop_r64_rex_effect_exact_data 0x100000a17 0x41 0x5c (by decide) (by decide)) rfl rfl rfl
  obtain ⟨t3,p3⟩ := TracedRestoring.popSlot layout p4 (by decide) 0xa1b 2
    (pop_r64_rex_effect_step_data 0x100000a19 0x41 0x5d (by decide) (by decide) (by decide))
    (pop_r64_rex_effect_exact_data 0x100000a19 0x41 0x5d (by decide) (by decide)) rfl rfl rfl
  obtain ⟨t2,p2⟩ := TracedRestoring.popSlot layout p3 (by decide) 0xa1d 2
    (pop_r64_rex_effect_step_data 0x100000a1b 0x41 0x5e (by decide) (by decide) (by decide))
    (pop_r64_rex_effect_exact_data 0x100000a1b 0x41 0x5e (by decide) (by decide)) rfl rfl rfl
  obtain ⟨t1,p1⟩ := TracedRestoring.popSlot layout p2 (by decide) 0xa1f 2
    (pop_r64_rex_effect_step_data 0x100000a1d 0x41 0x5f (by decide) (by decide) (by decide))
    (pop_r64_rex_effect_exact_data 0x100000a1d 0x41 0x5f (by decide) (by decide)) rfl rfl rfl
  obtain ⟨t0,p0⟩ := TracedRestoring.popSlot layout p1 (by decide) 0xa20 1
    (pop_r64_effect_step_data 0x100000a1f 0x5d (by decide) (by decide))
    (pop_r64_effect_exact_data 0x100000a1f 0x5d (by decide)) rfl rfl rfl
  exact TracedRestoring.leave layout p0 rfl rfl

variable [StackModel σ]

theorem toolArgs_header_ret_traced (layout : SavedLayout toolArgsCode s)
    (h : Binary.Site toolArgsCode s 0x440)
    (invalid : 7 ≤ (dword s 7).toNat ∨ (dword s 2).toNat = 0 ∨ argsMax < (dword s 2).toNat) :
    ∃ t, TracedRejected toolArgsCode s t := by
  obtain ⟨a,pa,_⟩ := toolSave layout h
  obtain ⟨b,pb,gb⟩ := x44d pa.toSite.tracked
  obtain ⟨d,pd,gd⟩ := x454 pb
  rw [BitVec.xor_self] at gd
  obtain ⟨e,pe,ge,fe⟩ := x457 pd
  obtain ⟨f,pf,gf⟩ := x45a pe
  have tag : dword d 7 = dword s 7 := by
    rw [dword,dword,gd,gb]
    exact congrArg (BitVec.setWidth 32) (pa.keep 7 (by decide) (by decide))
  have tagFlag : cond e 7 = !decide ((dword s 7).toNat ≤ 6) := by rw [fe,tag]
  rw [tagFlag] at pf
  have low : gpr f 4 = slotSP s 6 - 0x158 := by
    rw [gf,ge,gd,gb]
    exact congrArg (· - (0x158 : Word)) pa.sp
  have zero : dword f 13 = 0 := by rw [dword,gf,ge,gd]; rfl
  have jump : ∃ z, Cursor toolArgsCode a z 0xa0c ∧
      gpr z 4 = slotSP s 6 - 0x158 ∧ dword z 13 = 0 := by
    by_cases small : (dword s 7).toNat ≤ 6
    · rw [decide_eq_true small] at pf
      obtain ⟨g,pg,gg⟩ := x460 pf
      obtain ⟨l,pl,gl,fl⟩ := x466 pg
      obtain ⟨m,pm,gm⟩ := x46b pl
      have word : gpr f 2 = gpr s 2 := by rw [gf,ge,gd,gb]; exact pa.keep 2 (by decide) (by decide)
      have len : dword g 0 = dword s 2 - 0x10001 := by
        rw [dword,gg,word,dword]
        change (((gpr s 2 + (-0x10001#64)).setWidth 32).setWidth 64).setWidth 32 = _
        rw [BitVec.setWidth_setWidth_of_le _ (by decide),BitVec.setWidth_eq,
          BitVec.setWidth_add _ _ (by decide),BitVec.sub_eq_add_neg]
        rfl
      have branch : cond l 2 = true := by
        rw [fl,len,decide_eq_true_eq,length_guard]
        exact invalid.resolve_left (by omega)
      rw [branch] at pm
      refine ⟨m,pm,?_,?_⟩
      · rw [gm,gl,gg]; exact low
      · rw [dword,gm,gl,gg]; exact zero
    · rw [decide_eq_false small] at pf
      exact ⟨f,pf,low,zero⟩
  obtain ⟨z,pz,stack,result⟩ := jump
  obtain ⟨v,pv,gv⟩ := xa0c pz
  obtain ⟨w,pw,gw⟩ := xa0f pv
  apply toolRestore (t := w) layout.toReturnLayout
  refine ⟨pw.toSite,.start (pa.path.join pw.route),pw.mem.trans pa.mem,?_,by intro i lo hi; omega,?_⟩
  · change gpr w 4 = _
    rw [gw,gv]
    change gpr z 4 + 0x158 = _
    rw [stack,BitVec.sub_add_cancel]
  · rw [gw,gv,result]; rfl

theorem toolArgs_header_ret (layout : SavedLayout toolArgsCode s)
    (h : Binary.Site toolArgsCode s 0x440)
    (invalid : 7 ≤ (dword s 7).toNat ∨ (dword s 2).toNat = 0 ∨ argsMax < (dword s 2).toNat) :
    ∃ t, Rejected toolArgsCode s t := by
  obtain ⟨u,r⟩ := toolArgs_header_ret_traced layout h invalid
  exact ⟨u,r.forget⟩

variable {raw out xs : Bytes}

theorem toolArgs_header_matches_prepare_traced (f : Frame) (layout : SavedLayout toolArgsCode s)
    (h : Binary.Site toolArgsCode s 0x440)
    (tag : (dword s 7).toNat = f.tag.toNat) (len : (dword s 2).toNat = f.body.length)
    (bad : f.tag ≥ 7 ∨ f.body = [] ∨ argsMax < f.body.length) :
    prepare f = none ∧ ∃ t n, Steps s t n ∧ TracedRejected toolArgsCode s t := by
  have invalid : 7 ≤ (dword s 7).toNat ∨ (dword s 2).toNat = 0 ∨ argsMax < (dword s 2).toNat := by
    rw [tag,len]
    rcases bad with a | b | c
    · exact .inl a
    · exact .inr (.inl (by rw [b]; rfl))
    · exact .inr (.inr c)
  obtain ⟨t,r⟩ := toolArgs_header_ret_traced layout h invalid
  obtain ⟨n,p⟩ := r.path.forget.path
  refine ⟨?_,t,n,p,r⟩
  rw [← toolArgs_model_matches_prepare]
  apply toolArgs_reject
  exact bad.imp_right (fun a => a.imp_right Or.inl)

theorem toolArgs_header_matches_prepare (f : Frame) (layout : SavedLayout toolArgsCode s)
    (h : Binary.Site toolArgsCode s 0x440)
    (tag : (dword s 7).toNat = f.tag.toNat) (len : (dword s 2).toNat = f.body.length)
    (bad : f.tag ≥ 7 ∨ f.body = [] ∨ argsMax < f.body.length) :
    prepare f = none ∧ ∃ t n, Steps s t n ∧ Rejected toolArgsCode s t := by
  obtain ⟨v,u,n,p,r⟩ := toolArgs_header_matches_prepare_traced f layout h tag len bad
  exact ⟨v,u,n,p,r.forget⟩

open JobChannel.Controller (word32 natWord32 octet_wide)
variable {x y : UInt8} {ys rest : Bytes}

private def StableText (s t : X86.State σ) : Prop :=
  ∀ r, r ≠ 3 → r ≠ 7 → r ≠ 10 → r ≠ 11 → r ≠ 12 → r ≠ 14 → r ≠ 15 → gpr t r = gpr s r

private structure TextAt (s t : X86.State σ) (i : Nat) (xs : Bytes) : Prop
    extends Cursor toolArgsCode s t i where
  stable : StableText s t
  acc : gpr t 0 = 1
  src : ByteSource t (gpr t 12) xs

omit [Bindings] translation events [MemoryModel σ] [StackModel σ] [DataModel σ] in
private theorem StableText.next (a : StableText s t) (b : StableText t u) : StableText s u :=
  fun r h3 h7 h10 h11 h12 h14 h15 =>
    (b r h3 h7 h10 h11 h12 h14 h15).trans (a r h3 h7 h10 h11 h12 h14 h15)

omit [StackModel σ] in
private theorem TextAt.move (h : TextAt s t i xs) (p : Cursor toolArgsCode t u j)
    (fix : StableText t u) (ptr : gpr u 12 = gpr t 12) : TextAt s u j xs :=
  ⟨h.toCursor.join p,h.stable.next fix,by rw [fix 0 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide),h.acc],by rw [ptr]; exact sameBytes h.src p.mem⟩

omit [StackModel σ] in
private theorem TextAt.skip (h : TextAt s t i (x::xs)) (p : Cursor toolArgsCode t u j)
    (fix : StableText t u) (ptr : gpr u 12 = gpr t 12 + 1) : TextAt s u j xs :=
  ⟨h.toCursor.join p,h.stable.next fix,by rw [fix 0 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide),h.acc],
    by rw [ptr]; exact sameBytes (h.src.cut (d := [x]) (raw := xs)) p.mem⟩

omit [StackModel σ] in
private theorem TextAt.byte (h : TextAt s t i (x::xs)) : DataReadable t (gpr t 12 + 0) 1 ∧
    memLoad t.external (gpr t 12 + 0) 8 = x.toBitVec :=
  ⟨h.src.read 0 (by simp),resident8 h.src.data 0 (by simp)⟩

private def TextResult (s : X86.State σ) (ok : Bool) : Prop :=
  ∃ t, Cursor toolArgsCode s t (if ok then 0x58c else 0xa0c) ∧ StableText s t

private structure TextLoopAt (s t : X86.State σ) (xs : Bytes) : Prop extends TextAt s t 0x480 xs where
  len : dword t 14 = word32 xs.length
  size : xs.length < 2^32

private structure LeadAt (s t : X86.State σ) (i : Nat) (x : UInt8) (xs : Bytes) : Prop
    extends TextAt s t i xs where
  value : gpr t 3 = x.toBitVec.setWidth 64
  left : dword t 10 = word32 xs.length
  size : xs.length+1 < 2^32
  nz : (dword t 7 == 0) = false
  bad : octet t 15 = 1

omit [StackModel σ] in
private theorem textEnd (h : TextLoopAt s t []) : TextResult s true := by
  obtain ⟨a,pa,ga,fa⟩ := x480 h.toSite.tracked
  obtain ⟨b,pb,gb⟩ := x483 pa
  rw [fa,h.len] at pb
  exact ⟨b,h.toCursor.join pb,h.stable.next (by intro r _ _ _ _ _ _ _; rw [gb,ga])⟩

omit [StackModel σ] in
private theorem textFetch (h : TextLoopAt s t (x::xs)) :
    ∃ u, LeadAt s u 0x49b x xs := by
  obtain ⟨a,pa,ga,fa⟩ := x480 h.toSite.tracked
  obtain ⟨b,pb,gb⟩ := x483 pa
  rw [fa,h.len,nonzero (by simp) h.size] at pb
  obtain ⟨d,pd,gd⟩ := x489 pb
  have hd := h.toTextAt.move pd (by
    intro r _ ne _ _ _ _ _; rw [gd,gb,ga,setReg,ite_eq_right ne]) (by rw [gd,gb,ga]; rfl)
  obtain ⟨e,pe,ge⟩ := x48c pd hd.byte.1
  obtain ⟨f,pf,gf⟩ := x491 pe
  obtain ⟨g,pg,gg⟩ := x494 pf
  obtain ⟨u,pu,gu⟩ := x498 pg
  have count : dword f 7 = word32 (xs.length+1) := by
    rw [dword,gf,ge,gd,show dword b 14 = word32 (xs.length+1) by rw [dword,gb,ga]; exact h.len]; exact narrow32 _
  refine ⟨u,h.toTextAt.skip pu ?_ ?_,?_,?_,h.size,?_,?_⟩
  · intro r n3 n7 n10 _ n12 _ n15
    rw [gu,gg,gf,ge,gd,gb,ga]
    simp only [setReg,ite_eq_right n3,ite_eq_right n7,ite_eq_right n10,ite_eq_right n12,ite_eq_right n15]
  · rw [gu,gg,gf,ge,gd,gb,ga]; rfl
  · rw [gu,gg,gf,ge,hd.byte.2]; rfl
  · rw [dword,gu,gg]
    change (((gpr f 7 + (-1#64)).setWidth 32).setWidth 64).setWidth 32 = _
    rw [narrow32,BitVec.setWidth_add _ _ (by decide)]
    change dword f 7 + (-1#32) = _
    rw [count,← BitVec.sub_eq_add_neg]; exact decrease _
  · rw [show dword u 7 = dword f 7 by rw [dword,gu,gg]; rfl,count]
    exact nonzero (by omega) h.size
  · rw [octet,gu]; exact setWidth_mergeGPR8 _ _

private theorem textFail (h : TextAt s t 0x4e3 xs) (flag : octet t 15 = 1)
    (nz : (dword t 7 == 0) = false) : TextResult s false := by
  obtain ⟨a,pa,ga,fa⟩ := x4e3 h.toSite.tracked
  obtain ⟨b,pb,gb⟩ := x4e6 pa
  rw [fa,flag] at pb
  obtain ⟨d,pd,gd⟩ := x4e8 pb
  obtain ⟨e,pe,ge,fe⟩ := x584 pd
  obtain ⟨u,pu,gu⟩ := x586 pe
  rw [fe,show dword d 7 = dword t 7 by rw [dword,gd,gb,ga]; rfl,nz] at pu
  exact ⟨u,h.toCursor.join pu,h.stable.next (by intro r _ _ _ _ _ _ _; rw [gu,ge,gd,gb,ga])⟩

private theorem textBadLead (h : TextAt s t 0x4e0 xs) (flag : octet t 15 = 1)
    (nz : (dword t 7 == 0) = false) : TextResult s false := by
  obtain ⟨a,pa,ga⟩ := x4e0 h.toSite.tracked
  have ha := h.move pa (by intro r _ _ _ _ _ n _; rw [ga,setReg,ite_eq_right n]) (by rw [ga]; rfl)
  exact textFail ha (by rw [octet,ga]; exact flag) (by rw [dword,ga]; exact nz)

omit [StackModel σ] in
private theorem textMore (h : TextAt s t 0x4e3 xs) (flag : octet t 15 = 0)
    (len : dword t 14 = word32 xs.length) (size : xs.length < 2^32) : ∃ u, TextLoopAt s u xs := by
  obtain ⟨a,pa,ga,fa⟩ := x4e3 h.toSite.tracked
  obtain ⟨b,pb,gb⟩ := x4e6 pa
  rw [fa,flag] at pb
  exact ⟨b,h.move pb (by intro r _ _ _ _ _ _ _; rw [gb,ga]) (by rw [gb,ga]),
    by rw [dword,gb,ga]; exact len,size⟩

omit [StackModel σ] in
private theorem LeadAt.move (h : LeadAt s t i x xs) (p : Cursor toolArgsCode t u j)
    (fix : ∀ r, r ≠ 11 → r ≠ 14 → gpr u r = gpr t r) : LeadAt s u j x xs := by
  refine ⟨h.toTextAt.move p (fun r _ _ _ q _ n _ => fix r q n) (fix 12 (by decide) (by decide)),
    (fix 3 (by decide) (by decide)).trans h.value,?_,h.size,?_,?_⟩
  · rw [dword,fix 10 (by decide) (by decide)]; exact h.left
  · rw [dword,fix 7 (by decide) (by decide)]; exact h.nz
  · rw [octet,fix 15 (by decide) (by decide)]; exact h.bad

omit [Bindings] in
private theorem leadTest : ∀ x : UInt8, ((x.toBitVec.setWidth 64).setWidth 32 == 0) = decide (x = 0) ∧
    x.toBitVec.msb = !decide (x.toNat < 128) ∧
    (decide (((((x.toBitVec.setWidth 64 + 11).setWidth 32).setWidth 64).setWidth 8).toNat < 205)) =
      !decide (194 ≤ x.toNat ∧ x.toNat ≤ 244) := by decide

private def leadPC (x : UInt8) :=
  if x = 0 then 0x4e0 else if x.toNat < 128 then 0x4a3
  else if 194 ≤ x.toNat ∧ x.toNat ≤ 244 then 0x4ba else 0x4e0

omit [StackModel σ] in
private theorem textClass (h : LeadAt s t 0x49b x xs) : ∃ u, LeadAt s u (leadPC x) x xs := by
  obtain ⟨a,pa,ga,fa⟩ := x49b h.toSite.tracked
  obtain ⟨b,pb,gb⟩ := x49d pa
  rw [fa,dword,h.value,(leadTest x).1] at pb
  rw [leadPC]
  by_cases zero : x = 0
  · rw [ite_eq_left zero]; rw [decide_eq_true zero] at pb
    exact ⟨b,h.move pb (by intro r _ _; rw [gb,ga])⟩
  rw [ite_eq_right zero]; rw [decide_eq_false zero] at pb
  obtain ⟨d,pd,gd,fd⟩ := x49f pb
  obtain ⟨e,pe,ge⟩ := x4a1 pd
  rw [fd,octet,gb,ga,h.value,octet_wide,(leadTest x).2.1] at pe
  by_cases asc : x.toNat < 128
  · rw [ite_eq_left asc]; rw [decide_eq_true asc] at pe
    exact ⟨e,h.move pe (by intro r _ _; rw [ge,gd,gb,ga])⟩
  rw [ite_eq_right asc]; rw [decide_eq_false asc] at pe
  obtain ⟨f,pf,gf⟩ := x4b0 pe
  obtain ⟨g,pg,gg,fg⟩ := x4b4 pf
  obtain ⟨u,pu,gu⟩ := x4b8 pg
  have same : ∀ r, r ≠ 11 → r ≠ 14 → gpr u r = gpr t r := by
    intro r ne _; rw [gu,gg,gf,ge,gd,gb,ga,setReg,ite_eq_right ne]
  have test : cond g 2 = !decide (194 ≤ x.toNat ∧ x.toNat ≤ 244) := by
    rw [fg,octet,gf,ge,gd,gb,ga,h.value]; exact (leadTest x).2.2
  rw [test] at pu
  by_cases ok : 194 ≤ x.toNat ∧ x.toNat ≤ 244
  · rw [decide_eq_true ok] at pu; rw [ite_eq_left ok]; exact ⟨u,h.move pu same⟩
  · rw [decide_eq_false ok] at pu; rw [ite_eq_right ok]; exact ⟨u,h.move pu same⟩

private theorem textAscii (h : LeadAt s t 0x4a3 x xs) : ∃ u, TextLoopAt s u xs := by
  obtain ⟨a,pa,ga⟩ := x4a3 h.toSite.tracked
  obtain ⟨b,pb,gb⟩ := x4a6 pa
  obtain ⟨d,pd,gd⟩ := x4e0 pb
  have hd := h.toTextAt.move pd (by
    intro r _ _ _ _ _ q n; rw [gd,gb,ga]; simp only [setReg,ite_eq_right q,ite_eq_right n])
    (by rw [gd,gb,ga]; rfl)
  have len : dword d 14 = word32 xs.length := by
    rw [dword,gd,show dword b 10 = word32 xs.length by rw [dword,gb,ga]; exact h.left]
    exact narrow32 _
  exact textMore hd (by rw [octet,gd,gb,ga,BitVec.xor_self]; rfl) len (Nat.lt_of_succ_lt h.size)

omit [Bindings] in
private theorem widthValue (b : UInt8) :
    (if decide (b.toNat < 224) then (1#32) else
      (((3#32) - (0 + BitVec.ofNat 32 (decide (b.toNat < 240)).toNat)).setWidth 64).setWidth 32)
     = word32 (widthAfter b) := by
  unfold widthAfter
  by_cases a : b.toNat < 224
  · rw [decide_eq_true a,ite_eq_left a]; rfl
  by_cases c : b.toNat < 240
  · rw [decide_eq_false a,decide_eq_true c,ite_eq_right a,ite_eq_left c]; rfl
  · rw [decide_eq_false a,decide_eq_false c,ite_eq_right a,ite_eq_right c]; rfl

omit [StackModel σ] in
private theorem textWidth (h : LeadAt s t 0x4ba x xs) :
    ∃ u, LeadAt s u 0x4ce x xs ∧ dword u 11 = word32 (widthAfter x) := by
  obtain ⟨a,pa,ga,fa⟩ := x4ba h.toSite.tracked
  obtain ⟨b,pb,gb,fb⟩ := x4bd pa
  obtain ⟨d,pd,gd⟩ := x4c3 pb
  obtain ⟨e,pe,ge,fe⟩ := x4c7 pd
  obtain ⟨u,pu,gu⟩ := x4ca pe
  have byte : octet d 3 = x.toBitVec := by
    rw [octet,gd,gb,ga]
    change (gpr t 3).setWidth 8 = _
    rw [h.value,octet_wide]
  have cf : (CoreTransfer.status b).CF = decide (x.toNat < 240) := by
    change cond b 2 = _
    rw [fb,fa,octet,h.value,octet_wide]; rfl
  have two : dword e 11 = (((3#32) -
      (0 + BitVec.ofNat 32 (decide (x.toNat < 240)).toNat)).setWidth 64).setWidth 32 := by
    rw [dword,ge,gd,cf,dword,gb]; rfl
  have one : dword e 0 = 1 := by
    rw [dword,ge,gd,gb,ga]
    change (gpr t 0).setWidth 32 = _
    rw [h.acc]; rfl
  refine ⟨u,h.move pu ?_,?_⟩
  · intro r ne _; rw [gu,ge,gd,gb,ga]; simp only [setReg,ite_eq_right ne]
  · rw [dword,gu,fe,byte,one,two]
    exact (narrow32 _).trans (widthValue x)

omit [Bindings] in
private theorem widthSize (x : UInt8) : 1 ≤ widthAfter x ∧ widthAfter x < 2^32 := by
  unfold widthAfter; split <;> first | omega | (split <;> omega)

private theorem textReserve (h : LeadAt s t 0x4ba x xs) :
    if xs.length < widthAfter x then TextResult s false else
    ∃ u, LeadAt s u 0x4ed x xs ∧ dword u 11 = word32 (widthAfter x) ∧
      dword u 14 = word32 (xs.length - widthAfter x) := by
  obtain ⟨a,ha,width⟩ := textWidth h
  obtain ⟨b,pb,gb⟩ := x4ce ha.toSite.tracked
  obtain ⟨d,pd,gd,fd⟩ := x4d1 pb
  obtain ⟨e,pe,ge⟩ := x4d4 pd
  have count : dword b 14 = word32 xs.length := by rw [dword,gb,ha.left]; exact narrow32 _
  have w : dword b 11 = word32 (widthAfter x) := by rw [dword,gb]; exact width
  have low := Nat.lt_of_succ_lt h.size
  have top := (widthSize x).2
  rw [fd,count,w,natWord32 low,natWord32 top] at pe
  split
  · rename_i lt
    rw [decide_eq_true lt] at pe
    obtain ⟨f,pf,gf⟩ := x4d6 pe
    have hf := ha.move pf (by intro r _ n; rw [gf,ge,gd,gb]; simp only [setReg,ite_eq_right n])
    exact textBadLead hf.toTextAt hf.bad hf.nz
  · rename_i enough
    rw [decide_eq_false enough] at pe
    refine ⟨e,ha.move pe ?_,?_,?_⟩
    · intro r _ n; rw [ge,gd,gb]; simp only [setReg,ite_eq_right n]
    · rw [dword,ge,gd]; exact w
    · rw [dword,ge,gd,count,w,lower (Nat.le_of_not_lt enough) top]
      exact narrow32 _

private def SpecialOK (x y : UInt8) : Prop :=
  (x.toNat = 224 → 160 ≤ y.toNat) ∧ (x.toNat = 237 → y.toNat < 160) ∧
  (x.toNat = 240 → 144 ≤ y.toNat) ∧ (x.toNat = 244 → y.toNat < 144)

private instance (x y : UInt8) : Decidable (SpecialOK x y) := by unfold SpecialOK; infer_instance

omit [Bindings] in
private theorem cmpLead : ∀ x : UInt8,
    let b := (x.toBitVec.setWidth 64).setWidth 32
    decide (b.toInt ≤ 239) = decide (x.toNat ≤ 239) ∧
    (b == 224) = decide (x.toNat = 224) ∧ (b == 237) = decide (x.toNat = 237) ∧
    (b == 240) = decide (x.toNat = 240) ∧ (b == 244) = decide (x.toNat = 244) := by decide

private theorem specialRange (h : LeadAt s t 0x4ed x (y::ys)) :
    ∃ u, Cursor toolArgsCode t u (if SpecialOK x y then 0x53c else 0x4e0) ∧ gpr u = gpr t := by
  have rd {a : X86.State σ} {n : Nat} (p : Cursor toolArgsCode t a n) (r : gpr a = gpr t) :
      DataReadable a (gpr a 12 + 0) 1 ∧ memLoad a.external (gpr a 12 + 0) 8 = y.toBitVec :=
    (h.toTextAt.move p (by intro j _ _ _ _ _ _ _; rw [r]) (by rw [r])).byte
  obtain ⟨sign,c224,c237,c240,c244⟩ := cmpLead x
  unfold SpecialOK
  obtain ⟨a1,pa1,ga1,fz1⟩ := x4ed h.toSite.tracked
  obtain ⟨z1,pz1,gz1⟩ := x4f3 pa1
  have rz1 := gz1.trans (ga1.trans rfl)
  rw [fz1,dword,h.value,sign] at pz1
  by_cases b1 : x.toNat ≤ 239
  · rw [decide_eq_true b1] at pz1
    obtain ⟨a2,pa2,ga2,fz2⟩ := x4f5 pz1
    obtain ⟨z2,pz2,gz2⟩ := x4fb pa2
    have rz2 := gz2.trans (ga2.trans rz1)
    rw [fz2,dword,rz1,h.value,c224] at pz2
    by_cases b2 : x.toNat = 224
    · rw [decide_eq_true b2] at pz2
      obtain ⟨a3,pa3,ga3,fz3⟩ := x563 pz2 (rd pz2 rz2).1
      obtain ⟨z3,pz3,gz3⟩ := x568 pa3
      have rz3 := gz3.trans (ga3.trans rz2)
      rw [fz3,(rd pz2 rz2).2] at pz3
      rw [show y.toBitVec.toNat = y.toNat by rfl] at pz3
      by_cases b3 : y.toNat < 160
      · rw [decide_eq_true b3] at pz3
        rw [ite_eq_right (by omega)]
        exact ⟨z3,pz3,rz3⟩
      rw [decide_eq_false b3] at pz3
      obtain ⟨a4,pa4,ga4,fz4⟩ := x56e pz3
      obtain ⟨z4,pz4,gz4⟩ := x574 pa4
      have rz4 := gz4.trans (ga4.trans rz3)
      rw [fz4,dword,rz3,h.value,c244] at pz4
      rw [decide_eq_false (by omega : ¬(x.toNat = 244))] at pz4
      obtain ⟨a5,pa5,ga5,fz5⟩ := x576 pz4
      obtain ⟨z5,pz5,gz5⟩ := x57c pa5
      have rz5 := gz5.trans (ga5.trans rz4)
      rw [fz5,dword,rz4,h.value,c240] at pz5
      rw [decide_eq_false (by omega : ¬(x.toNat = 240))] at pz5
      obtain ⟨a6,pa6,ga6,fz6⟩ := x4fd pz5
      obtain ⟨z6,pz6,gz6⟩ := x503 pa6
      have rz6 := gz6.trans (ga6.trans rz5)
      rw [fz6,dword,rz5,h.value,c237] at pz6
      rw [decide_eq_false (by omega : ¬(x.toNat = 237))] at pz6
      rw [ite_eq_left (by omega)]
      exact ⟨z6,pz6,rz6⟩
    rw [decide_eq_false b2] at pz2
    obtain ⟨a7,pa7,ga7,fz7⟩ := x4fd pz2
    obtain ⟨z7,pz7,gz7⟩ := x503 pa7
    have rz7 := gz7.trans (ga7.trans rz2)
    rw [fz7,dword,rz2,h.value,c237] at pz7
    by_cases b7 : x.toNat = 237
    · rw [decide_eq_true b7] at pz7
      obtain ⟨a8,pa8,ga8,fz8⟩ := x505 pz7 (rd pz7 rz7).1
      obtain ⟨z8,pz8,gz8⟩ := x50a pa8
      have rz8 := gz8.trans (ga8.trans rz7)
      rw [fz8,(rd pz7 rz7).2] at pz8
      rw [show y.toBitVec.toNat = y.toNat by rfl] at pz8
      by_cases b8 : y.toNat ≤ 159
      · rw [decide_eq_true b8] at pz8
        obtain ⟨a9,pa9,ga9,fz9⟩ := x50c pz8
        obtain ⟨z9,pz9,gz9⟩ := x512 pa9
        have rz9 := gz9.trans (ga9.trans rz8)
        rw [fz9,dword,rz8,h.value,c244] at pz9
        rw [decide_eq_false (by omega : ¬(x.toNat = 244))] at pz9
        obtain ⟨a10,pa10,ga10,fz10⟩ := x514 pz9
        obtain ⟨z10,pz10,gz10⟩ := x51a pa10
        have rz10 := gz10.trans (ga10.trans rz9)
        rw [fz10,dword,rz9,h.value,c240] at pz10
        rw [decide_eq_false (by omega : ¬(x.toNat = 240))] at pz10
        obtain ⟨z11,pz11,gz11⟩ := x51c pz10
        have rz11 := gz11.trans rz10
        rw [ite_eq_left (by omega)]
        exact ⟨z11,pz11,rz11⟩
      rw [decide_eq_false b8] at pz8
      rw [ite_eq_right (by omega)]
      exact ⟨z8,pz8,rz8⟩
    rw [decide_eq_false b7] at pz7
    rw [ite_eq_left (by omega)]
    exact ⟨z7,pz7,rz7⟩
  rw [decide_eq_false b1] at pz1
  obtain ⟨a12,pa12,ga12,fz12⟩ := x51e pz1
  obtain ⟨z12,pz12,gz12⟩ := x524 pa12
  have rz12 := gz12.trans (ga12.trans rz1)
  rw [fz12,dword,rz1,h.value,c240] at pz12
  by_cases b12 : x.toNat = 240
  · rw [decide_eq_true b12] at pz12
    obtain ⟨a13,pa13,ga13,fz13⟩ := x526 pz12 (rd pz12 rz12).1
    obtain ⟨z13,pz13,gz13⟩ := x52b pa13
    have rz13 := gz13.trans (ga13.trans rz12)
    rw [fz13,(rd pz12 rz12).2] at pz13
    rw [show y.toBitVec.toNat = y.toNat by rfl] at pz13
    by_cases b13 : y.toNat < 144
    · rw [decide_eq_true b13] at pz13
      rw [ite_eq_right (by omega)]
      exact ⟨z13,pz13,rz13⟩
    rw [decide_eq_false b13] at pz13
    obtain ⟨a14,pa14,ga14,fz14⟩ := x52d pz13
    obtain ⟨z14,pz14,gz14⟩ := x533 pa14
    have rz14 := gz14.trans (ga14.trans rz13)
    rw [fz14,dword,rz13,h.value,c244] at pz14
    rw [decide_eq_false (by omega : ¬(x.toNat = 244))] at pz14
    rw [ite_eq_left (by omega)]
    exact ⟨z14,pz14,rz14⟩
  rw [decide_eq_false b12] at pz12
  obtain ⟨a15,pa15,ga15,fz15⟩ := x52d pz12
  obtain ⟨z15,pz15,gz15⟩ := x533 pa15
  have rz15 := gz15.trans (ga15.trans rz12)
  rw [fz15,dword,rz12,h.value,c244] at pz15
  by_cases b15 : x.toNat = 244
  · rw [decide_eq_true b15] at pz15
    obtain ⟨a16,pa16,ga16,fz16⟩ := x535 pz15 (rd pz15 rz15).1
    obtain ⟨z16,pz16,gz16⟩ := x53a pa16
    have rz16 := gz16.trans (ga16.trans rz15)
    rw [fz16,(rd pz15 rz15).2] at pz16
    rw [show y.toBitVec.toNat = y.toNat by rfl] at pz16
    by_cases b16 : y.toNat ≤ 143
    · rw [decide_eq_true b16] at pz16
      rw [ite_eq_left (by omega)]
      exact ⟨z16,pz16,rz16⟩
    rw [decide_eq_false b16] at pz16
    rw [ite_eq_right (by omega)]
    exact ⟨z16,pz16,rz16⟩
  rw [decide_eq_false b15] at pz15
  rw [ite_eq_left (by omega)]
  exact ⟨z15,pz15,rz15⟩

private structure TailAt (s t : X86.State σ) (i : Nat) (xs rest : Bytes) : Prop
    extends TextAt s t i (xs ++ rest) where
  left : dword t 14 = word32 rest.length
  size : xs.length + rest.length < 2^32
  nz : (dword t 7 == 0) = false

omit [StackModel σ] in
private theorem TailAt.same (h : TailAt s t i xs rest) (p : Cursor toolArgsCode t u j)
    (r : gpr u = gpr t) : TailAt s u j xs rest :=
  ⟨h.toTextAt.move p (by intro k _ _ _ _ _ _ _; rw [r]) (by rw [r]),by rw [dword,r]; exact h.left,
    h.size,by rw [dword,r]; exact h.nz⟩

omit [Bindings] in
private theorem highBits : ∀ x : UInt8, (x.toBitVec &&& 192 == 128) =
    decide (128 ≤ x.toNat ∧ x.toNat < 192) := by decide

omit [StackModel σ] in
private theorem trailByte (h : TailAt s t 0x540 (x::xs) rest) (cnt : dword t 11 = word32 xs.length) :
    ∃ u, TailAt s u (if 128 ≤ x.toNat ∧ x.toNat < 192 then 0x55c else 0x4e3) xs rest ∧
      dword u 11 = word32 xs.length - 1 ∧ (octet u 10 = if xs.length = 0 then 1 else 0) ∧
      octet u 15 = if 128 ≤ x.toNat ∧ x.toNat < 192 then 0 else 1 := by
  have base : TextAt s t 0x540 (x::(xs++rest)) := h.toTextAt
  obtain ⟨a,pa,ga⟩ := x540 base.toSite.tracked base.byte.1
  obtain ⟨b,pb,gb⟩ := x545 pa
  obtain ⟨d,pd,gd⟩ := x548 pb
  obtain ⟨e,pe,ge,fe⟩ := x54b pd
  obtain ⟨f,pf,gf⟩ := x54f pe
  obtain ⟨g,pg,gg,fg⟩ := x553 pf
  obtain ⟨z,pz,gz,fz⟩ := x556 pg
  obtain ⟨u,pu,gu⟩ := x55a pz
  have n := h.size
  rw [List.length_cons] at n
  have count : dword d 11 = word32 xs.length := by rw [dword,gd,gb,ga]; exact cnt
  have carry : cond e 2 = decide (xs.length < 1) := by rw [fe,count,natWord32 (by omega)]; rfl
  have byte : octet b 3 = x.toBitVec := by
    rw [octet,gb,ga,base.byte.2]
    exact octet_wide _
  have maskedByte : octet f 3 = x.toBitVec &&& 192 := by
    rw [octet,gf,ge,gd,byte]; exact setWidth_mergeGPR8 _ _
  have flag : cond g 5 = !decide (128 ≤ x.toNat ∧ x.toNat < 192) := by rw [fg,maskedByte,highBits]
  have copied := base.skip pu (by
    intro r a3 _ a10 a11 a12 _ a15
    rw [gu,gz,gg,gf,ge,gd,gb,ga]
    simp only [setReg,ite_eq_right a3,ite_eq_right a10,ite_eq_right a11,ite_eq_right a12,ite_eq_right a15])
    (by rw [gu,gz,gg,gf,ge,gd,gb,ga]; rfl)
  have pc : (if cond z 5 then 0x4e3 else 0x55c : Nat) =
      if 128 ≤ x.toNat ∧ x.toNat < 192 then 0x55c else 0x4e3 := by
    rw [fz,flag]; by_cases ok : 128 ≤ x.toNat ∧ x.toNat < 192 <;> simp [ok]
  rw [pc] at copied
  refine ⟨u,⟨copied,?_,by omega,?_⟩,?_,?_,?_⟩
  · rw [dword,gu,gz,gg,gf,ge,gd,gb,ga]; exact h.left
  · rw [dword,gu,gz,gg,gf,ge,gd,gb,ga]; exact h.nz
  · rw [dword,gu,gz,gg,gf,ge,count]; exact narrow32 _
  · rw [octet,gu,gz,gg,gf,carry]
    change (mergeGPR 8 (if decide (xs.length < 1) then 1 else 0) (gpr e 10)).setWidth 8 = _
    rw [setWidth_mergeGPR8]
    simp only [decide_eq_true_eq,Nat.lt_one_iff]
  · rw [octet,gu,gz,flag]
    change (mergeGPR 8 (if !decide (128 ≤ x.toNat ∧ x.toNat < 192) then 1 else 0) (gpr g 15)).setWidth 8 = _
    rw [setWidth_mergeGPR8]
    by_cases ok : 128 ≤ x.toNat ∧ x.toNat < 192 <;> simp [ok]

private theorem trailBytes (h : TailAt s t 0x540 (x::xs) rest) (cnt : dword t 11 = word32 xs.length) :
    if ∀ b ∈ x::xs, 128 ≤ b.toNat ∧ b.toNat < 192 then ∃ u, TextLoopAt s u rest
    else TextResult s false := by
  induction xs generalizing t x
  all_goals
    obtain ⟨a,ha,remn,last,flag⟩ := trailByte h cnt
    simp only [List.forall_mem_cons]
    by_cases ok : 128 ≤ x.toNat ∧ x.toNat < 192
    · rw [ite_eq_left ok] at ha flag
      obtain ⟨b,pb,gb,fb⟩ := x55c ha.toSite.tracked
      obtain ⟨d,pd,gd⟩ := x55f pb
      rw [fb,last] at pd
      have hd := ha.same pd (gd.trans gb)
      have n := ha.size
      first
      | rw [ite_eq_left (show ([] : Bytes).length = 0 by rfl)] at hd
        obtain ⟨e,pe,ge⟩ := x561 hd.toSite.tracked
        have he := hd.same pe ge
        rw [ite_eq_left ⟨ok,by simp⟩]
        exact textMore he.toTextAt (by rw [octet,ge,gd,gb]; exact flag) he.left (by omega)
      | rename_i y ys ih
        rw [ite_eq_right (show (y::ys).length ≠ 0 by simp)] at hd
        have next : dword d 11 = word32 ys.length := by
          rw [dword,gd,gb]; exact remn.trans (decrease _)
        have go := ih hd next
        simpa only [and_iff_right ok,List.forall_mem_cons] using go
    · rw [ite_eq_right ok] at ha flag
      rw [ite_eq_right (by intro h; exact ok h.1)]
      exact textFail ha.toTextAt flag ha.nz

private theorem checkTailGroup (h : LeadAt s t 0x4ed x ((y::ys)++rest))
    (lo : 194 ≤ x.toNat ∧ x.toNat ≤ 244) (size : (y::ys).length = widthAfter x)
    (cnt : dword t 11 = word32 (widthAfter x)) (left : dword t 14 = word32 rest.length) :
    if tailsOK x (y::ys) then ∃ u, TextLoopAt s u rest else TextResult s false := by
  obtain ⟨a,pa,ga⟩ := specialRange h
  have ha := h.move pa (by intro r _ _; rw [ga])
  have ok : tailsOK x (y::ys) = true ↔
      (∀ b ∈ y::ys, 128 ≤ b.toNat ∧ b.toNat < 192) ∧ SpecialOK x y := by
    rw [tailsOK,decide_eq_true_eq]
    exact ⟨fun q => ⟨q.2.2.2.1,q.2.2.2.2⟩,fun q => ⟨lo.1,lo.2,size,q.1,q.2⟩⟩
  by_cases valid : SpecialOK x y
  · rw [ite_eq_left valid] at ha
    obtain ⟨b,pb,gb⟩ := x53c ha.toSite.tracked
    obtain ⟨d,pd,gd⟩ := x53f pb
    have hd := ha.move pd (by intro r n _; rw [gd,gb,setReg,ite_eq_right n])
    have sz := h.size
    rw [List.length_append] at sz
    have tail : TailAt s d 0x540 (y::ys) rest := ⟨hd.toTextAt,by rw [dword,gd,gb,ga]; exact left,
      by omega,hd.nz⟩
    have num : dword d 11 = word32 ys.length := by
      rw [dword,gd,gb,show dword a 11 = word32 (ys.length+1) by
        rw [dword,ga]; rw [← size] at cnt; exact cnt]
      exact (narrow32 _).trans (decrease _)
    have test := trailBytes tail num
    split
    · rename_i yes; rw [ite_eq_left ((ok.mp yes).1)] at test; exact test
    · rename_i no; rw [ite_eq_right (fun good => no (ok.mpr ⟨good,valid⟩))] at test; exact test
  · rw [ite_eq_right valid] at ha
    rw [ite_eq_right (fun yes => valid (ok.mp yes).2)]
    exact textBadLead ha.toTextAt ha.bad ha.nz

private theorem textLong (h : LeadAt s t 0x4ba x xs) (lo : 194 ≤ x.toNat ∧ x.toNat ≤ 244) :
    if tailsOK x (xs.take (widthAfter x)) then ∃ u, TextLoopAt s u (xs.drop (widthAfter x))
    else TextResult s false := by
  have reserve := textReserve h
  by_cases short : xs.length < widthAfter x
  · rw [ite_eq_left short] at reserve
    have invalid : ¬tailsOK x (xs.take (widthAfter x)) = true := by
      have lt : (xs.take (widthAfter x)).length < widthAfter x := by rw [List.length_take]; omega
      cases eq : xs.take (widthAfter x) with
      | nil => intro b; contradiction
      | cons y ys =>
        rw [eq] at lt
        intro bad
        exact (Nat.ne_of_lt lt) ((tailsOK_iff ..).mp bad).count
    rw [ite_eq_right invalid]; exact reserve
  rw [ite_eq_right short] at reserve
  obtain ⟨a,ha,cnt,left⟩ := reserve
  have width : (xs.take (widthAfter x)).length = widthAfter x := by rw [List.length_take]; omega
  have same := List.take_append_drop (widthAfter x) xs
  cases eq : xs.take (widthAfter x) with
  | nil =>
    rw [eq,List.length_nil] at width
    have := (widthSize x).1
    omega
  | cons y ys =>
    rw [eq] at width same
    have ha' : LeadAt s a 0x4ed x ((y::ys)++xs.drop (widthAfter x)) := by rw [same]; exact ha
    exact checkTailGroup ha' lo width cnt (by rw [List.length_drop]; exact left)

private theorem textScan {fuel : Nat} (h : TextLoopAt s t xs) (enough : xs.length ≤ fuel) :
    TextResult s (textLoop fuel xs) := by
  induction fuel generalizing t xs with
  | zero =>
    have eq : xs = [] := by simpa using enough
    subst xs
    exact textEnd h
  | succ n ih =>
    cases xs with
    | nil => exact textEnd h
    | cons x xs =>
      rw [List.length_cons] at enough
      obtain ⟨a,ha⟩ := textFetch h
      obtain ⟨b,hb⟩ := textClass ha
      rw [leadPC] at hb
      rw [textLoop]
      by_cases zero : x = 0
      · subst x
        rw [ite_eq_left rfl] at hb
        exact textBadLead hb.toTextAt hb.bad hb.nz
      rw [ite_eq_right zero] at hb
      by_cases ascii : x.toNat < 128
      · rw [ite_eq_left ascii] at hb
        rw [ite_eq_left ascii,bne_iff_ne.mpr zero,Bool.true_and]
        obtain ⟨d,hd⟩ := textAscii hb
        exact ih hd (by omega)
      rw [ite_eq_right ascii] at hb ⊢
      by_cases valid : 194 ≤ x.toNat ∧ x.toNat ≤ 244
      · rw [ite_eq_left valid] at hb
        have next := textLong hb valid
        cases eq : tailsOK x (xs.take (widthAfter x)) with
        | false =>
          rw [eq] at next
          exact next
        | true =>
          rw [eq] at next
          obtain ⟨d,hd⟩ := next
          exact ih hd (by rw [List.length_drop]; omega)
      rw [ite_eq_right valid] at hb
      have bad : tailsOK x (xs.take (widthAfter x)) = false := by
        cases xs.take (widthAfter x) with
        | nil => rfl
        | cons y ys =>
          apply Bool.eq_false_iff.mpr
          intro good
          have scalar := (tailsOK_iff ..).mp good
          exact valid ⟨scalar.low,scalar.high⟩
      rw [bad]; exact textBadLead hb.toTextAt hb.bad hb.nz

def tagMemory (s : X86.State σ) : σ :=
  memStore (savedMemory s 6) (slotSP s 1 + (-60#64)) (dword s 7)

structure TextLayout (s : X86.State σ) (raw : Bytes) : Prop extends SavedLayout toolArgsCode s where
  save : ∀ t : X86.State σ, t.external = savedMemory s 6 → DataWritable t (slotSP s 1 + (-60#64)) 4
  load : ∀ t : X86.State σ, t.external = tagMemory s →
    CodeIn toolArgsCode.code t ∧ ByteSource t (gpr s 6) raw
  stack : ReturnLayout s (tagMemory s)

structure AfterText (s t : X86.State σ) (pc : Nat) : Prop extends Binary.Site toolArgsCode t pc where
  path : Binary.LocalPath toolArgsCode s t
  mem : t.external = tagMemory s
  sp : gpr t 4 = slotSP s 6 - 0x158
  bp : gpr t 5 = slotSP s 1
  zero : dword t 13 = 0
  keep : ∀ j ∈ ([1,2,6,8,9] : List Reg), gpr t j = gpr s j

structure TracedAfterText (s t : X86.State σ) (pc : Nat) : Prop extends Binary.Site toolArgsCode t pc where
  path : LocalPath toolArgsCode s t
  mem : t.external = tagMemory s
  sp : gpr t 4 = slotSP s 6 - 0x158
  bp : gpr t 5 = slotSP s 1
  zero : dword t 13 = 0
  keep : ∀ j ∈ ([1,2,6,8,9] : List Reg), gpr t j = gpr s j

omit [DataModel σ] [StackModel σ] in
theorem TracedAfterText.forget {pc : Nat} (p : TracedAfterText s t pc) : AfterText s t pc :=
  ⟨p.toSite,p.path.forget,p.mem,p.sp,p.bp,p.zero,p.keep⟩

private theorem textEnter (l : TextLayout s raw) (h : Binary.Site toolArgsCode s 0x440)
    (tag : (dword s 7).toNat ≤ 6) (count : (dword s 2).toNat = raw.length)
    (size : 0 < raw.length ∧ raw.length ≤ argsMax) :
    ∃ t, TracedAfterText s t 0x480 ∧ TextLoopAt t t raw := by
  obtain ⟨a,pa,bp⟩ := toolSave l.toSavedLayout h
  obtain ⟨b,pb,gb⟩ := x44d pa.toSite.tracked
  obtain ⟨d,pd,gd⟩ := x454 pb
  rw [BitVec.xor_self] at gd
  obtain ⟨e,pe,ge,fe⟩ := x457 pd
  obtain ⟨f,pf,gf⟩ := x45a pe
  have td : dword d 7 = dword s 7 := by
    rw [dword,gd,gb]
    exact congrArg (BitVec.setWidth 32) (pa.keep 7 (by decide) (by decide))
  rw [fe,td,decide_eq_true tag] at pf
  obtain ⟨g,pg,gg⟩ := x460 pf
  obtain ⟨m,pm,gm,fm⟩ := x466 pg
  obtain ⟨z,pz,gz⟩ := x46b pm
  have word : gpr f 2 = gpr s 2 := by rw [gf,ge,gd,gb]; exact pa.keep 2 (by decide) (by decide)
  have len : dword g 0 = dword s 2 - 0x10001 := by
    rw [dword,gg,word,dword]
    change (((gpr s 2 + (-0x10001#64)).setWidth 32).setWidth 64).setWidth 32 = _
    rw [narrow32,BitVec.setWidth_add _ _ (by decide),BitVec.sub_eq_add_neg]
    rfl
  have ok : cond m 2 = false := by
    rw [fm,len,decide_eq_false_iff_not,length_guard,count]; omega
  rw [ok] at pz
  have fp : gpr z 5 = slotSP s 1 := by rw [gz,gm,gg,gf,ge,gd,gb]; exact bp
  have tz : dword z 7 = dword s 7 := by rw [dword,gz,gm,gg,gf,ge]; exact td
  obtain ⟨y,w⟩ := x471 pz.toSite (by rw [fp]; exact l.save z (pz.mem.trans pa.mem))
  have mem : y.external = tagMemory s := by rw [w.mem,fp,tz,pz.mem,pa.mem]; rfl
  have site : Binary.Site toolArgsCode y 0x474 := ⟨w.ready,w.rip,h.wide,(l.load y mem).1⟩
  obtain ⟨r,pr,gr⟩ := x474 site.tracked
  obtain ⟨q,pq,gq⟩ := x479 pr
  obtain ⟨v,pv,gv⟩ := x47c pq
  obtain ⟨u,pu,gu⟩ := x47f pv
  have keep : ∀ j ∈ ([1,2,6,8,9] : List Reg), gpr u j = gpr s j := by
    intro j hj
    rw [gu,gv,gq,gr,w.regs,gz,gm,gg,gf,ge,gd,gb]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with hj | hj | hj | hj | hj <;> subst j
    all_goals first | exact pa.keep 1 (by decide) (by decide) | exact pa.keep 2 (by decide) (by decide) | exact pa.keep 6 (by decide) (by decide) | exact pa.keep 8 (by decide) (by decide) | exact pa.keep 9 (by decide) (by decide)
  have writes := pu.mem.trans mem
  have route := (pa.path.join pz.route).join (u := y) (.cons (by rw [Member,pz.rip]; decide) w.trace (.nil _))
  refine ⟨u,⟨pu.toSite,route.join pu.route,writes,?_,?_,?_,keep⟩,
    ⟨pu.toSite.tracked,by intro j _ _ _ _ _ _ _; rfl,?_,?_⟩,?_,?_⟩
  · rw [gu,gv,gq,gr,w.regs,gz,gm,gg,gf,ge,gd,gb]
    exact congrArg (· - (0x158 : Word)) pa.sp
  · rw [gu,gv,gq,gr,w.regs]; exact fp
  · rw [dword,gu,gv,gq,gr,w.regs,gz,gm,gg,gf,ge,gd]; rfl
  · rw [gu,gv,gq,gr]; rfl
  · have src : gpr u 12 = gpr u 6 := by rw [gu,gv]; rfl
    rw [src,keep 6 (by decide)]
    exact (l.load u writes).2
  · have len' : dword r 2 = dword s 2 := by
      rw [dword,gr,w.regs,gz,gm,gg]
      exact congrArg (BitVec.setWidth 32) word
    rw [dword,gu,gv,gq,len',← count]
    change ((dword s 2).setWidth 64).setWidth 32 = BitVec.ofNat 32 (dword s 2).toNat
    rw [narrow32,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  · rw [← count]; exact (dword s 2).isLt

theorem toolArgs_text_steps_traced (l : TextLayout s raw) (h : Binary.Site toolArgsCode s 0x440)
    (tag : (dword s 7).toNat ≤ 6) (count : (dword s 2).toNat = raw.length)
    (size : 0 < raw.length ∧ raw.length ≤ argsMax) :
    ∃ t n, Steps s t n ∧ TracedAfterText s t (if text raw then 0x58c else 0xa0c) := by
  obtain ⟨a,ha,start⟩ := textEnter l h tag count size
  have result : TextResult a (text raw) := by
    rw [← checkText_eq]; exact textScan start (Nat.le_refl _)
  obtain ⟨t,p,same⟩ := result
  have path := ha.path.join p.route
  obtain ⟨n,steps⟩ := path.path
  refine ⟨t,n,steps,p.toSite,path,p.mem.trans ha.mem,?_,?_,?_,?_⟩
  · exact (same 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans ha.sp
  · exact (same 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans ha.bp
  · rw [dword,same 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact ha.zero
  · intro r hr
    apply Eq.trans _ (ha.keep r hr)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with q | q | q | q | q <;> subst r <;> apply same <;> decide

theorem toolArgs_text_steps (l : TextLayout s raw) (h : Binary.Site toolArgsCode s 0x440)
    (tag : (dword s 7).toNat ≤ 6) (count : (dword s 2).toNat = raw.length)
    (size : 0 < raw.length ∧ raw.length ≤ argsMax) :
    ∃ t n, Steps s t n ∧ AfterText s t (if text raw then 0x58c else 0xa0c) := by
  obtain ⟨u,n,p,r⟩ := toolArgs_text_steps_traced l h tag count size
  exact ⟨u,n,p,r.forget⟩

theorem toolArgs_utf8_ret_traced (l : TextLayout s raw) (h : Binary.Site toolArgsCode s 0x440)
    (tag : (dword s 7).toNat ≤ 6) (count : (dword s 2).toNat = raw.length)
    (size : 0 < raw.length ∧ raw.length ≤ argsMax) (invalid : text raw = false) :
    ∃ t, TracedReturned toolArgsCode s t (tagMemory s) 0 := by
  obtain ⟨a,_,_,ha⟩ := toolArgs_text_steps_traced l h tag count size
  rw [invalid] at ha
  obtain ⟨b,pb,gb⟩ := xa0c ha.toSite.tracked
  obtain ⟨d,pd,gd⟩ := xa0f pb
  apply toolRestore (t := d) l.stack
  refine ⟨pd.toSite,.start (ha.path.join pd.route),pd.mem.trans ha.mem,?_,by intro i lo hi; omega,?_⟩
  · change gpr d 4 = _
    rw [gd,gb]
    change gpr a 4 + 0x158 = _
    rw [ha.sp]
    exact BitVec.sub_add_cancel _ _
  · rw [gd,gb,ha.zero]; rfl

theorem toolArgs_utf8_ret (l : TextLayout s raw) (h : Binary.Site toolArgsCode s 0x440)
    (tag : (dword s 7).toNat ≤ 6) (count : (dword s 2).toNat = raw.length)
    (size : 0 < raw.length ∧ raw.length ≤ argsMax) (invalid : text raw = false) :
    ∃ t, Returned toolArgsCode s t (tagMemory s) 0 := by
  obtain ⟨u,r⟩ := toolArgs_utf8_ret_traced l h tag count size invalid
  exact ⟨u,r.forget⟩

theorem toolArgs_early_reject_traced (f : Frame) (l : TextLayout s f.body)
    (h : Binary.Site toolArgsCode s 0x440) (tag : (dword s 7).toNat = f.tag.toNat)
    (len : (dword s 2).toNat = f.body.length)
    (bad : f.tag ≥ 7 ∨ f.body = [] ∨ argsMax < f.body.length ∨ text f.body = false) :
    prepare f = none ∧ ∃ t n, Steps s t n ∧
      (TracedRejected toolArgsCode s t ∨ TracedReturned toolArgsCode s t (tagMemory s) 0) := by
  by_cases invalid : f.tag ≥ 7 ∨ f.body = [] ∨ argsMax < f.body.length
  · obtain ⟨no,t,n,p,r⟩ := toolArgs_header_matches_prepare_traced f l.toSavedLayout h tag len invalid
    exact ⟨no,t,n,p,.inl r⟩
  have no : prepare f = none := (toolArgs_model_matches_prepare f).symm.trans (toolArgs_reject bad)
  simp only [not_or] at invalid
  obtain ⟨lt,ne,short⟩ := invalid
  have small : (dword s 7).toNat ≤ 6 := by rw [tag]; have n : ¬7 ≤ f.tag.toNat := lt; omega
  have size : 0 < f.body.length ∧ f.body.length ≤ argsMax := ⟨List.length_pos_iff.mpr ne,by omega⟩
  obtain ⟨t,r⟩ := toolArgs_utf8_ret_traced l h small len size (((bad.resolve_left lt).resolve_left ne).resolve_left short)
  obtain ⟨n,p⟩ := r.path.forget.path
  exact ⟨no,t,n,p,.inr r⟩

theorem toolArgs_early_reject (f : Frame) (l : TextLayout s f.body)
    (h : Binary.Site toolArgsCode s 0x440) (tag : (dword s 7).toNat = f.tag.toNat)
    (len : (dword s 2).toNat = f.body.length)
    (bad : f.tag ≥ 7 ∨ f.body = [] ∨ argsMax < f.body.length ∨ text f.body = false) :
    prepare f = none ∧ ∃ t n, Steps s t n ∧
      (Rejected toolArgsCode s t ∨ Returned toolArgsCode s t (tagMemory s) 0) := by
  obtain ⟨v,u,n,p,r⟩ := toolArgs_early_reject_traced f l h tag len bad
  exact ⟨v,u,n,p,r.imp (fun h => h.forget) (fun h => h.forget)⟩

variable {pre tail : Bytes}

def objSP (s : X86.State σ) : Word := slotSP s 6 - 0x158
def slot (s : X86.State σ) (n : Nat) : Word := slotSP s 1 + (-BitVec.ofNat 64 n)
def objEnd (s : X86.State σ) : Word := gpr s 6 + (dword s 2).setWidth 64
def objCur (s : X86.State σ) (xs : Bytes) : Word := objEnd s - BitVec.ofNat 64 xs.length
def tagWidth (tool : Tool) : Mask := tool.tag.toBitVec.setWidth 32
def primaryAddr (tool : Tool) : Word := if tool.tag = 5 then 0x100003096 else 0x1000031a5
def pathAddr (s : X86.State σ) (second : Bool) := if second then gpr s 8 else gpr s 1
def stringAddr (s : X86.State σ) (value : Bool) := if value then gpr s 9 else tempPtr

structure ObjData where
  rest : Bytes
  temp : Bytes
  out : Buffers

def initialData (raw : Bytes) : ObjData := ⟨raw,[],blank⟩
def afterString (d : ObjData) (value : Bool) : ObjData :=
  let r := string d.rest
  if value then ⟨r.rest,d.temp,{d.out with value := r.stores}⟩
  else ⟨r.rest,r.stores,d.out⟩

def parserReturns : List Nat := [0x6ab,0x6e0,0x706,0x71f,0x738,0x761,0x7ae]

structure ObjFrame (s a : X86.State σ) (m : σ) (pc : Nat) : Prop where
  caller : pc ∈ parserReturns
  sp : stackPtr a = objSP s - 8
  bp : gpr a 5 = slotSP s 1
  mem : a.external = memStore m (objSP s - 8) (pcAt pc)

structure PathFrame (s a : X86.State σ) (m : σ) (second : Bool) : Prop where
  sp : gpr a 4 = objSP s
  bp : gpr a 5 = slotSP s 1
  mem : a.external = m
  dst : gpr a 0 = pathAddr s second

def ByteSourceAtTag (s : X86.State σ) (raw : Bytes) : Prop :=
  ∀ t : X86.State σ, t.external = tagMemory s → ByteSource t (gpr s 6) raw

inductive ArgWrites (s : X86.State σ) (tool : Tool) : Nat → ObjData → σ → Prop where
  | beginArgs {raw : Bytes} : raw.length = (dword s 2).toNat → ByteSourceAtTag s raw →
      ArgWrites s tool 0 (initialData raw) (tagMemory s)
  | start {d m} : ArgWrites s tool 0 d m →
      ArgWrites s tool 1 d (memStore m (slot s 56) (objCur s d.rest))
  | limit {d m} : ArgWrites s tool 1 d m →
      ArgWrites s tool 2 d (memStore m (slot s 48) (objEnd s))
  | value {d m} : ArgWrites s tool 2 d m → ArgWrites s tool 3 d (memStore m (gpr s 9) (0#8))
  | second {d m} : ArgWrites s tool 3 d m → ArgWrites s tool 4 d (memStore m (gpr s 8) (0#8))
  | first {d m} : ArgWrites s tool 4 d m → ArgWrites s tool 5 d (memStore m (gpr s 1) (0#8))
  | saveSecond {d m} : ArgWrites s tool 5 d m →
      ArgWrites s tool 6 d (memStore m (slot s 104) (gpr s 8))
  | saveValue {d m} : ArgWrites s tool 6 d m →
      ArgWrites s tool 7 d (memStore m (slot s 112) (gpr s 9))
  | saveKey {d m} : ArgWrites s tool 7 d m →
      ArgWrites s tool 8 d (memStore m (slot s 120) (primaryAddr tool))
  | saveFirst {d m} : ArgWrites s tool 8 d m →
      ArgWrites s tool 9 d (memStore m (slot s 96) (gpr s 1))
  | saveWant {d m} : ArgWrites s tool 9 d m →
      ArgWrites s tool 10 d (memStore m (slot s 64) (wanted tool))
  | cursor {stage d m pre xs} : ArgWrites s tool stage d m → d.rest = pre ++ xs →
      ArgWrites s tool stage {d with rest := xs} (memStore m (slot s 56) (objCur s xs))
  | compare {d m a pc} : ArgWrites s tool 10 d m → ObjFrame s a m pc →
      ArgWrites s tool 10 d (libSpill a)
  | read {d m a pc value after} : ArgWrites s tool 10 d m → ObjFrame s a m pc →
      gpr a 7 = slot s 56 → gpr a 6 = stringAddr s value →
      StringWrites a d.rest (d.rest.length - (string d.rest).rest.length) (string d.rest).stores after →
      d.rest.drop (d.rest.length - (string d.rest).rest.length) = (string d.rest).rest →
      ArgWrites s tool 10 (afterString d value) after
  | pathError {d m a second v buf after} : ArgWrites s tool 10 d m → PathFrame s a m second →
      d.temp = v ++ [0] → 0 ∉ v → PathWrites a v buf after →
      ArgWrites s tool 10 d after
  | pathOK {d m a second v buf after} : ArgWrites s tool 10 d m → PathFrame s a m second →
      d.temp = v ++ [0] → 0 ∉ v → buf.length < 256 → PathOutput a v buf after →
      ArgWrites s tool 10 {d with out := putPath d.out second (buf ++ [0])} after

structure OutputAt (s t : X86.State σ) (o : Buffers) : Prop where
  first : ByteSource t (gpr s 1) o.first
  second : ByteSource t (gpr s 8) o.second
  value : ByteSource t (gpr s 9) o.value

structure ObjView (s t : X86.State σ) (tool : Tool) (stage : Nat) (d : ObjData) : Prop where
  code : CodeIn toolArgsCode.code t
  stack : ReturnLayout s t.external
  input : ByteSource t (objCur s d.rest) d.rest
  room : d.rest.length ≤ (objEnd s).toNat
  table : ∀ b, DataReadable t (spaceAddr b) 1 ∧
    memLoad t.external (spaceAddr b) 8 = if readerSpace b then 1 else 0
  write : ∀ k ∈ ([48,56,96,104,112,120] : List Nat), DataWritable t (slot s k) 8
  wantWrite : DataWritable t (slot s 64) 4
  clear : ∀ r ∈ ([1,8,9] : List Reg), DataWritable t (gpr s r) 1
  call : DataWritable t (objSP s - 8) 8
  tag : DataReadable t (slot s 60) 4
  tagVal : memLoad t.external (slot s 60) 32 = tagWidth tool
  cursor : DataReadable t (slot s 56) 8
  pos : 1 ≤ stage → memLoad t.external (slot s 56) 64 = objCur s d.rest
  limit : DataReadable t (slot s 48) 8
  endVal : 2 ≤ stage → memLoad t.external (slot s 48) 64 = objEnd s
  first : DataReadable t (slot s 96) 8
  firstVal : stage = 10 → memLoad t.external (slot s 96) 64 = gpr s 1
  second : DataReadable t (slot s 104) 8
  secondVal : stage = 10 → memLoad t.external (slot s 104) 64 = gpr s 8
  value : DataReadable t (slot s 112) 8
  valueVal : stage = 10 → memLoad t.external (slot s 112) 64 = gpr s 9
  key : DataReadable t (slot s 120) 8
  keyVal : stage = 10 → memLoad t.external (slot s 120) 64 = primaryAddr tool
  want : DataReadable t (slot s 64) 4
  wantVal : stage = 10 → memLoad t.external (slot s 64) 32 = wanted tool
  outputs : stage = 10 → OutputAt s t d.out
  temp : stage = 10 → ByteSource t tempPtr d.temp

inductive KeywordAt : Word → Bytes → Prop where
  | first (tool : Tool) : KeywordAt (primaryAddr tool) (primary tool)
  | content : KeywordAt 0x1000030fd (literal "content")
  | mode : KeywordAt 0x1000032c3 (literal "mode")
  | toKey : KeywordAt 0x1000030d1 (literal "to")

structure ObjectLayout (s : X86.State σ) (tool : Tool) : Prop where
  view : ∀ {t : X86.State σ} {stage d}, ArgWrites s tool stage d t.external → ObjView s t tool stage d
  parse : ∀ {a : X86.State σ} {d m pc value}, ArgWrites s tool 10 d m → ObjFrame s a m pc →
    gpr a 7 = slot s 56 → gpr a 6 = stringAddr s value →
    CodeIn stringCode.code a ∧ PairLayout a d.rest
  compare : ∀ {a : X86.State σ} {d m pc key target}, ArgWrites s tool 10 d m → ObjFrame s a m pc →
    gpr a 7 = tempPtr → d.temp = key ++ [0] → 0 ∉ key → KeywordAt (gpr a 6) target →
    CodeIn strcmpCode.code a ∧ LibLayout strcmpCode a ∧
      ∀ t : X86.State σ, t.external = libSpill a →
        CStringAt t (gpr a 7) key ∧ CStringAt t (gpr a 6) target
  path : ∀ {a : X86.State σ} {d m second v}, ArgWrites s tool 10 d m → PathFrame s a m second →
    d.temp = v ++ [0] → 0 ∉ v → PathLayout a v (tool.tag == 0)

variable {tool : Tool} {stage : Nat} {d : ObjData} {o : Buffers} {value second : Bool}
variable {seen : Mask} {key target v : Bytes}

private structure ObjAt (s t : X86.State σ) (tool : Tool) (stage : Nat) (d : ObjData) (i : Nat) : Prop
    extends Binary.Site toolArgsCode t i where
  walk : ParserRoute s t
  writes : ArgWrites s tool stage d t.external
  sp : gpr t 4 = objSP s
  bp : gpr t 5 = slotSP s 1

omit [StackModel σ] in
private theorem ObjAt.move (h : ObjAt s t tool stage d i) (p : Cursor toolArgsCode t u j)
    (sp : gpr u 4 = gpr t 4) (bp : gpr u 5 = gpr t 5) : ObjAt s u tool stage d j :=
  ⟨p.toSite,h.walk.join (.ofLocal p.route),by rw [p.mem]; exact h.writes,sp.trans h.sp,bp.trans h.bp⟩

omit [StackModel σ] in
private theorem ObjAt.store {n : Nat} {a : Word} {b : BitVec n} {next : ObjData} {level : Nat}
    (h : ObjAt s t tool stage d i) (l : ObjectLayout s tool) (w : PutBlock t u j a b)
    (writes : ArgWrites s tool level next u.external)
    (low : (pcAt i).toNat < 0x1000018d9 := by decide) : ObjAt s u tool level next j :=
  ⟨⟨w.ready,w.rip,h.wide,(l.view writes).code⟩,h.walk.join (.one h.rip w.trace low),writes,
    by rw [w.regs,h.sp],by rw [w.regs,h.bp]⟩

omit [StackModel σ] in
private theorem ObjAt.frame {dest pc : Nat} {a : X86.State σ}
    (h : ObjAt s t tool stage d i) (push : Pushed t a dest (pcAt pc)) (allowed : pc ∈ parserReturns) :
    ObjFrame s a t.external pc := by
  have sp : pushAddr t = objSP s - 8 := congrArg (· - (8 : Word)) h.sp
  exact ⟨allowed,push.sp.trans sp,(push.keep 5 (by decide)).trans h.bp,by rw [push.mem,sp]⟩

omit [StackModel σ] in
private theorem ObjAt.back {dest pc : Nat} {a : X86.State σ} {next : ObjData}
    (h : ObjAt s t tool 10 d i) (l : ObjectLayout s tool) (push : Pushed t a dest (pcAt pc))
    (result : TracedReturned c a u after verdict) (writes : ArgWrites s tool 10 next u.external)
    (low : (pcAt i).toNat < 0x1000018d9 := by decide) (early : Early c := by decide) :
    ObjAt s u tool 10 next pc ∧ ∀ r ∈ preserved, gpr u r = gpr t r := by
  have ip : u.RIP = pcAt pc := by
    rw [result.rip]; change memLoad a.external (stackPtr a) 64 = _; rw [push.sp,push.slot]
  have keep : ∀ r ∈ preserved, gpr u r = gpr t r := by
    intro r hr
    have n : ∀ x ∈ preserved, x ≠ 4 := by decide
    rw [result.saved r hr,push.keep r (by simpa using n r hr)]
  refine ⟨⟨⟨result.ready,ip,h.wide,(l.view writes).code⟩,
    (h.walk.join (.one h.rip push.trace low)).join (.ofFlow (result.path.resume (by rw [ip]; exact push.resume)) early),writes,?_,
    (keep 5 (by decide)).trans h.bp⟩,keep⟩
  change stackPtr u = _
  rw [result.sp,push.sp,pushAddr,BitVec.sub_add_cancel]; exact h.sp

omit [StackModel σ] in
private theorem ObjAt.push (h : ObjAt s t tool stage d i) (l : ObjectLayout s tool) :
    DataWritable t (pushAddr t) 8 := by
  rw [show pushAddr t = objSP s - 8 from congrArg (· - (8 : Word)) h.sp]
  exact (l.view h.writes).call

private theorem readString {pc : Nat} {a : X86.State σ}
    (l : ObjectLayout s tool) (h : ObjAt s t tool 10 d i)
    (push : Pushed t a 0xa30 (pcAt pc)) (src : gpr a 7 = slot s 56)
    (dst : gpr a 6 = stringAddr s value) (allowed : pc ∈ parserReturns := by decide)
    (low : (pcAt i).toNat < 0x1000018d9 := by decide) :
    ∃ u, ObjAt s u tool 10 (afterString d value) pc ∧
      (∀ r ∈ preserved, gpr u r = gpr t r) ∧
      dword u 0 = if (string d.rest).success then 1 else 0 := by
  obtain ⟨code,layout⟩ := l.parse h.writes (h.frame push allowed) src dst
  obtain ⟨u,ret⟩ := string_ret_traced layout ⟨push.ready,push.rip,h.wide,code⟩
  have writes := h.writes.read (h.frame push allowed) src dst ret.writes ret.rest
  obtain ⟨hu,keep⟩ := h.back l push ret.returned writes low
  refine ⟨u,hu,keep,?_⟩
  rw [dword,ret.returned.value]
  cases (string d.rest).success <;> rfl

private theorem readKey {pc : Nat} {a : X86.State σ}
    (l : ObjectLayout s tool) (h : ObjAt s t tool 10 d i)
    (push : Pushed t a 0xf90 (pcAt pc)) (src : gpr a 7 = tempPtr)
    (eq : d.temp = key ++ [0]) (nz : 0 ∉ key) (word : KeywordAt (gpr a 6) target)
    (allowed : pc ∈ parserReturns := by decide)
    (low : (pcAt i).toNat < 0x1000018d9 := by decide) :
    ∃ u, ObjAt s u tool 10 d pc ∧
      (∀ r ∈ preserved, gpr u r = gpr t r) ∧
      (dword u 0 == 0) = decide (key = target) := by
  obtain ⟨code,layout,input⟩ := l.compare h.writes (h.frame push allowed) src eq nz word
  obtain ⟨u,r,ret,test⟩ := strcmp_ret_traced ⟨push.ready,push.rip,h.wide,code⟩ layout input
  have writes : ArgWrites s tool 10 d u.external := by
    rw [ret.mem]; exact h.writes.compare (h.frame push allowed)
  obtain ⟨hu,keep⟩ := h.back l push ret writes low
  refine ⟨u,hu,keep,?_⟩
  rw [dword,ret.value,narrow32]
  exact Bool.eq_iff_iff.mpr (by rw [beq_iff_eq,decide_eq_true_eq,test])

structure UnwindObj (c : Region) (s t : X86.State σ) (pc k : Nat) (after : σ) (verdict : Word) : Prop
    extends Binary.Site c t pc where
  path : ParserRoute s t
  mem : t.external = after
  sp : stackPtr t = slotSP s k
  saved : ∀ i, k ≤ i → i < 6 → gpr t (savedIndex i) = gpr s (savedIndex i)
  value : gpr t 0 = verdict

structure ObjectRet (s t : X86.State σ) (after : σ) (verdict : Word) : Prop where
  path : Walk s t
  rip : t.RIP = stackTop s
  ready : ReadyToStep t
  sp : stackPtr t = stackPtr s + 8
  mem : t.external = after
  saved : ∀ j ∈ preserved, gpr t j = gpr s j
  value : gpr t 0 = verdict

structure CheckedObjectRet (s t : X86.State σ) (after : σ) (verdict : Word) : Prop where
  route : ToolsTrace.Returning t.RIP (Walk s t) (ParserRoute s t)
  rip : t.RIP = stackTop s
  ready : ReadyToStep t
  sp : stackPtr t = stackPtr s + 8
  mem : t.external = after
  saved : ∀ j ∈ preserved, gpr t j = gpr s j
  value : gpr t 0 = verdict

omit [StackModel σ] [DataModel σ] in
theorem CheckedObjectRet.path (h : CheckedObjectRet s t after verdict) : Walk s t :=
  h.route.forget

omit [Bindings] in
private theorem objSavedRegs : ∀ k : Fin 6, savedIndex k.val ≠ 0 ∧ savedIndex k.val ≠ 4 ∧
    ∀ j : Fin 6, k.val < j.val → savedIndex j.val ≠ savedIndex k.val := by decide

omit [StackModel σ] in
private theorem UnwindObj.popSlot (layout : ReturnLayout s after) (h : UnwindObj c s t i (k+1) after verdict)
    (lt : k < 6) (j len : Nat) {bs : Bytes}
    (step : StepEffect (DataPopPre (pcAt i)) (codeRange (pcAt i) bs)
      (popR64Effect (σ := σ) (pcAt i) len (savedIndex k)))
    (writes : StepExact (DataPopPre (pcAt i)) (codeRange (pcAt i) bs)
      (popR64Effect (σ := σ) (pcAt i) len (savedIndex k)))
    (base : pcAt c.base + BitVec.ofNat 64 (i-c.base) = pcAt i)
    (bytes : (c.bytes.drop (i-c.base)).take bs.length = bs)
    (dest : pcAt i + BitVec.ofNat 64 len = pcAt j)
    (_range : (pcAt c.base).toNat ≤ (pcAt i).toNat ∧
      (pcAt i).toNat < (pcAt c.base).toNat + c.bytes.length := by decide)
    (low : (pcAt i).toNat < 0x1000018d9 := by decide)
    (raw : ToolsTrace.EncodingAt i bs := by unfold ToolsTrace.EncodingAt; kernel_rfl)
    (flow : ToolsTrace.Flows i j := by unfold ToolsTrace.Flows ToolsTrace.Enough; kernel_rfl)
    (access : JobChannel.HTTPS.Agent.ToolsTrace.operandAt i = .take := by kernel_rfl) :
    ∃ u, UnwindObj c s u j k after verdict := by
  obtain ⟨slot,val⟩ := layout.read k lt t h.mem
  have top : stackTop t = gpr s (savedIndex k) := by
    change memLoad t.external (stackPtr t) 64 = _
    rw [h.sp,val]
  obtain ⟨u,ready,rip,pop⟩ := ToolsTrace.popReg h.toSite (by rw [h.sp]; exact slot)
    j (savedIndex k) len step writes base bytes dest raw flow access
  have mem := pop.mem.trans h.mem
  refine ⟨u,⟨ready,rip,h.wide,CodeIn.of_external_eq pop.mem h.text⟩,
    h.path.join (.one h.rip pop.trace low),mem,?_,?_,?_⟩
  · rw [pop.rsp,h.sp,slotSP]
    exact BitVec.sub_add_cancel _ _
  · intro n lo hi
    by_cases eq : k = n
    · subst n; exact pop.set.trans top
    have ne : savedIndex n ≠ savedIndex k :=
      (objSavedRegs ⟨k,lt⟩).2.2 ⟨n,hi⟩ (by dsimp; omega)
    have sp : savedIndex n ≠ 4 := (objSavedRegs ⟨n,hi⟩).2.1
    exact (pop.keep _ (by simp; exact ⟨sp,ne⟩)).trans (h.saved _ (by omega) hi)
  · have nz : (0 : Reg) ≠ savedIndex k := Ne.symm (objSavedRegs ⟨k,lt⟩).1
    exact (pop.keep 0 (by simp; exact nz)).trans h.value

private theorem UnwindObj.leave (layout : ReturnLayout s after)
    (h : UnwindObj c s t i 0 after verdict)
    (base : pcAt c.base + BitVec.ofNat 64 (i-c.base) = pcAt i)
    (bytes : (c.bytes.drop (i-c.base)).take 1 = [0xc3])
    (_range : (pcAt c.base).toNat ≤ (pcAt i).toNat ∧
      (pcAt i).toNat < (pcAt c.base).toNat + c.bytes.length := by decide)
    (low : (pcAt i).toNat < 0x1000018d9 := by decide)
    (raw : ToolsTrace.EncodingAt i [0xc3] := by unfold ToolsTrace.EncodingAt; kernel_rfl)
    (access : JobChannel.HTTPS.Agent.ToolsTrace.operandAt i = .ret := by kernel_rfl) :
    ∃ u, CheckedObjectRet s u after verdict := by
  obtain ⟨slot,val⟩ := layout.top t h.mem
  have sp : stackPtr t = stackPtr s := h.sp
  have top : stackTop t = stackTop s := by
    change memLoad t.external (stackPtr t) 64 = _
    rw [sp,val]
  obtain ⟨u,r⟩ := ToolsTrace.ret h.toSite (by rw [sp]; exact slot) (by rw [top]; exact layout.target) base bytes raw access
  refine ⟨u,⟨h.path.path.join (walk_one r.step),
    fun zero => h.path.join (.one h.rip (r.trace zero) low)⟩,
    r.rip.trans top,r.ready,by rw [r.rsp,sp],r.mem.trans h.mem,?_,(r.keep 0 (by decide)).trans h.value⟩
  intro d hd
  have all : ∀ x ∈ preserved, x ≠ 4 ∧ ∃ i : Fin 6, savedIndex i.val = x := by decide
  obtain ⟨h4,l,eq⟩ := all d hd
  rw [r.keep d (by simpa using h4),← eq,h.saved _ (Nat.zero_le _) l.isLt]

private theorem objRestore (layout : ReturnLayout s after)
    (p6 : UnwindObj toolArgsCode s t 0xa16 6 after verdict) : ∃ u, CheckedObjectRet s u after verdict := by
  obtain ⟨t5,p5⟩ := UnwindObj.popSlot layout p6 (by decide) 0xa17 1
    (pop_r64_effect_step_data 0x100000a16 0x5b (by decide) (by decide))
    (pop_r64_effect_exact_data 0x100000a16 0x5b (by decide)) rfl rfl rfl
  obtain ⟨t4,p4⟩ := UnwindObj.popSlot layout p5 (by decide) 0xa19 2
    (pop_r64_rex_effect_step_data 0x100000a17 0x41 0x5c (by decide) (by decide) (by decide))
    (pop_r64_rex_effect_exact_data 0x100000a17 0x41 0x5c (by decide) (by decide)) rfl rfl rfl
  obtain ⟨t3,p3⟩ := UnwindObj.popSlot layout p4 (by decide) 0xa1b 2
    (pop_r64_rex_effect_step_data 0x100000a19 0x41 0x5d (by decide) (by decide) (by decide))
    (pop_r64_rex_effect_exact_data 0x100000a19 0x41 0x5d (by decide) (by decide)) rfl rfl rfl
  obtain ⟨t2,p2⟩ := UnwindObj.popSlot layout p3 (by decide) 0xa1d 2
    (pop_r64_rex_effect_step_data 0x100000a1b 0x41 0x5e (by decide) (by decide) (by decide))
    (pop_r64_rex_effect_exact_data 0x100000a1b 0x41 0x5e (by decide) (by decide)) rfl rfl rfl
  obtain ⟨t1,p1⟩ := UnwindObj.popSlot layout p2 (by decide) 0xa1f 2
    (pop_r64_rex_effect_step_data 0x100000a1d 0x41 0x5f (by decide) (by decide) (by decide))
    (pop_r64_rex_effect_exact_data 0x100000a1d 0x41 0x5f (by decide) (by decide)) rfl rfl rfl
  obtain ⟨t0,p0⟩ := UnwindObj.popSlot layout p1 (by decide) 0xa20 1
    (pop_r64_effect_step_data 0x100000a1f 0x5d (by decide) (by decide))
    (pop_r64_effect_exact_data 0x100000a1f 0x5d (by decide)) rfl rfl rfl
  exact UnwindObj.leave layout p0 rfl rfl

def ParserWrites (s : X86.State σ) (m : σ) : Prop :=
  m = savedMemory s 6 ∨ m = tagMemory s ∨
    ∃ tool stage d, ObjectLayout s tool ∧ ArgWrites s tool stage d m

def ArgsRun (s : X86.State σ) (result : Option Buffers) : Prop :=
  ∃ u, CheckedObjectRet s u u.external (if result.isSome then 1 else 0) ∧
    ParserWrites s u.external ∧ ∀ o, result = some o → OutputAt s u o

private theorem ObjAt.done {result : Option Buffers}
    (h : ObjAt s t tool stage d 0xa0c) (l : ObjectLayout s tool)
    (val : dword t 13 = if result.isSome then 1 else 0)
    (outputs : ∀ o, result = some o → stage = 10 ∧ o = d.out) : ArgsRun s result := by
  obtain ⟨a,pa,ga⟩ := xa0c h.toSite.tracked
  obtain ⟨b,pb,gb⟩ := xa0f pa
  have hb : UnwindObj toolArgsCode s b 0xa16 6 t.external (if result.isSome then 1 else 0) := by
    refine ⟨pb.toSite,h.walk.join (.ofLocal pb.route),pb.mem,?_,by intro i lo hi; omega,?_⟩
    · change gpr b 4 = _
      rw [gb,ga]
      change gpr t 4 + 0x158 = _
      rw [h.sp,objSP,BitVec.sub_add_cancel]
    · rw [gb,ga,val]; cases result.isSome <;> rfl
  obtain ⟨u,ret⟩ := objRestore (l.view h.writes).stack hb
  refine ⟨u,by rw [ret.mem]; exact ret,
    .inr (.inr ⟨tool,stage,d,l,by rw [ret.mem]; exact h.writes⟩),?_⟩
  intro out ok
  obtain ⟨lvl,rfl⟩ := outputs out ok
  have writes : ArgWrites s tool stage d u.external := by rw [ret.mem]; exact h.writes
  exact (l.view writes).outputs lvl

private theorem ObjAt.fail (h : ObjAt s t tool stage d 0xa0c) (l : ObjectLayout s tool)
    (zero : dword t 13 = 0) : ArgsRun s none :=
  h.done l zero (by intro _ eq; contradiction)

omit [Bindings] translation events [MemoryModel σ] [StackModel σ] [DataModel σ] in
private theorem curStep (s : X86.State σ) (x : UInt8) (xs : Bytes) :
    objCur s (x::xs) + 1 = objCur s xs := by
  rw [objCur,objCur,List.length_cons,BitVec.ofNat_add,← BitVec.sub_sub]
  exact BitVec.sub_add_cancel _ _

omit [Bindings] translation events [MemoryModel σ] [StackModel σ] [DataModel σ] in
private theorem curEnd (s : X86.State σ) (xs : Bytes) (room : xs.length ≤ (objEnd s).toNat) :
    (objCur s xs == objEnd s) = xs.isEmpty ∧
    decide ((objCur s xs).toNat < (objEnd s).toNat) = !xs.isEmpty := by
  have small : xs.length < 2^64 := Nat.lt_of_le_of_lt room (objEnd s).isLt
  have n : (objCur s xs).toNat = (objEnd s).toNat - xs.length := by
    rw [objCur,BitVec.toNat_sub,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small]
    have lt := (objEnd s).isLt
    omega
  cases xs with
  | nil => simp [objCur]
  | cons x xs =>
    have lt : (objCur s (x::xs)).toNat < (objEnd s).toNat := by simp only [List.length_cons] at *; omega
    exact ⟨beq_eq_false_iff_ne.mpr (fun e => Nat.ne_of_lt lt (congrArg BitVec.toNat e)),decide_eq_true lt⟩

omit [StackModel σ] in
private theorem ObjAt.consume {a : Word} {next : Word} (h : ObjAt s t tool stage d i)
    (l : ObjectLayout s tool) (w : PutBlock t u j a next) (addr : a = slot s 56)
    (eq : d.rest = pre ++ xs) (ptr : next = objCur s xs)
    (low : (pcAt i).toNat < 0x1000018d9 := by decide) :
    ObjAt s u tool stage {d with rest := xs} j :=
  h.store l w (by rw [w.mem,addr,ptr]; exact h.writes.cursor eq) low

omit [StackModel σ] in
private theorem ObjAt.head {r : Reg} (h : ObjAt s t tool stage d i)
    (l : ObjectLayout s tool) (eq : d.rest = x::xs) (ptr : gpr t r = objCur s d.rest) :
    DataReadable t (gpr t r + 0) 1 ∧ memLoad t.external (gpr t r + 0) 8 = x.toBitVec := by
  have src := (l.view h.writes).input
  rw [← ptr,eq] at src
  exact readFirst src

private def verdictFor (o : Buffers) (b : Bool) := if b then some o else none

private theorem finishObject (l : ObjectLayout s tool) (h : ObjAt s t tool 10 d 0xa01)
    (last : gpr t 0 = objEnd s) : ArgsRun s (verdictFor d.out d.rest.isEmpty) := by
  obtain ⟨a,pa,ga⟩ := xa01 h.toSite.tracked
  have ha : ObjAt s a tool 10 d 0xa04 := h.move pa (by rw [ga]; rfl) (by rw [ga]; rfl)
  have view := l.view ha.writes
  have addr : gpr a 5 + (-56#64) = slot s 56 := by rw [ha.bp]; rfl
  obtain ⟨b,pb,gb,fb⟩ := xa04 pa (by rw [addr]; exact view.cursor)
  obtain ⟨u,pu,gu⟩ := xa08 pb
  rw [fb,addr,view.pos (by decide),show gpr a 0 = objEnd s by rw [ga]; exact last,
    (curEnd s d.rest view.room).1] at gu
  have hu : ObjAt s u tool 10 d 0xa0c := h.move pu (by rw [gu,gb,ga]; rfl) (by rw [gu,gb,ga]; rfl)
  apply hu.done l
  · rw [dword,gu,gb,ga,BitVec.xor_self]
    cases d.rest.isEmpty
    · change (mergeGPR 8 0 0).setWidth 32 = 0#32; decide
    · change (mergeGPR 8 1 0).setWidth 32 = 1#32; decide
  · intro o eq
    cases e : d.rest.isEmpty <;> simp [verdictFor,e] at eq
    exact ⟨rfl,eq.symm⟩

private theorem finishCursor (l : ObjectLayout s tool) (h : ObjAt s t tool 10 d 0x9fd)
    (last : gpr t 0 = objEnd s) (pos : gpr t 1 = objCur s xs) (eq : d.rest = pre ++ xs) :
    ArgsRun s (verdictFor d.out xs.isEmpty) := by
  have addr : gpr t 5 + (-56#64) = slot s 56 := by rw [h.bp]; rfl
  obtain ⟨u,w⟩ := x9fd h.toSite (by rw [addr]; exact (l.view h.writes).write _ (by decide))
  exact finishObject l (h.consume l w addr eq pos) (by rw [w.regs,last])

omit [Bindings] in
private theorem tableAddr (b : UInt8) :
    b.toBitVec.setWidth 64 + ((0x100003320 : Word) <<< 0) + 0 = spaceAddr b := by
  simp [spaceAddr]

omit [Bindings] in
private theorem tableBit (b : UInt8) :
    (((if readerSpace b then 1 else 0) : BitVec 8) == 0) = !readerSpace b := by
  cases readerSpace b <;> decide

omit [StackModel σ] in
private theorem ObjAt.suffix (h : ObjAt s t tool stage d i) (l : ObjectLayout s tool)
    (eq : d.rest = pre ++ xs) :
    ByteSource t (objCur s xs) xs ∧ xs.length ≤ (objEnd s).toNat := by
  have src := (l.view h.writes).input
  have room := (l.view h.writes).room
  rw [eq] at src room
  rw [List.length_append] at room
  have bytes := src.cut (d := pre) (raw := xs)
  rw [bump,objCur,List.length_append,Nat.add_comm,BitVec.ofNat_add,← BitVec.sub_sub,
      BitVec.sub_add_cancel] at bytes
  exact ⟨bytes,by omega⟩

private theorem trailingLoop (l : ObjectLayout s tool) (h : ObjAt s t tool 10 d 0x9de)
    (last : gpr t 0 = objEnd s) (pos : gpr t 1 = objCur s xs)
    (table : gpr t 2 = 0x100003320) (eq : d.rest = pre ++ xs) :
    ArgsRun s (verdictFor d.out (space xs).isEmpty) := by
  induction xs generalizing t pre with
  | nil =>
    obtain ⟨a,pa,ga,fa⟩ := x9de h.toSite.tracked
    obtain ⟨b,pb,gb⟩ := x9e1 pa
    have cur : objCur s [] = objEnd s := by simp [objCur]
    rw [fa,pos,cur,last,beq_self_eq_true] at pb
    obtain ⟨u,pu,gu⟩ := x9fa pb
    have hu : ObjAt s u tool 10 d 0x9fd := h.move pu (by rw [gu,gb,ga]; rfl) (by rw [gu,gb,ga]; rfl)
    exact finishCursor l hu (by rw [gu,gb,ga]; exact last) (by rw [gu,gb,ga,last]; exact cur.symm) eq
  | cons x xs ih =>
    obtain ⟨a,pa,ga,fa⟩ := x9de h.toSite.tracked
    obtain ⟨b,pb,gb⟩ := x9e1 pa
    rw [fa,pos,last,(curEnd _ _ (h.suffix l eq).2).1] at pb
    have hb : ObjAt s b tool 10 d 0x9e3 := h.move pb (by rw [gb,ga]) (by rw [gb,ga])
    have src := (hb.suffix l eq).1
    have bp : gpr b 1 = objCur s (x::xs) := by rw [gb,ga,pos]
    rw [← bp] at src
    obtain ⟨c,pc,gc⟩ := x9e3 hb.toSite.tracked (readFirst src).1
    obtain ⟨e,pe,ge⟩ := x9e6 pc
    have he : ObjAt s e tool 10 d 0x9e9 := hb.move pe (by rw [ge,gc]; rfl) (by rw [ge,gc]; rfl)
    have ea : gpr e 6 + (gpr e 2 <<< 0) + 0 = spaceAddr x := by
      rw [ge,gc,(readFirst src).2,gb,ga]
      change x.toBitVec.setWidth 64 + (gpr t 2 <<< 0) + 0 = _
      rw [table]; exact tableAddr x
    obtain ⟨rd,val⟩ := (l.view he.writes).table x
    obtain ⟨f,pf,gf,ff⟩ := x9e9 pe (by rw [ea]; exact rd)
    obtain ⟨g,pg,gg⟩ := x9ed pf
    rw [ff,ea,val,tableBit,Bool.not_not] at pg
    cases yes : readerSpace x
    · rw [yes] at pg
      obtain ⟨m,pm,gm⟩ := x9ef pg
      obtain ⟨u,pu,gu⟩ := x9f2 pm
      have hu : ObjAt s u tool 10 d 0x9fd := by
        apply hb.move pu
        all_goals rw [gu,gm,gg,gf,ge,gc]; rfl
      rw [space,List.dropWhile_cons_of_neg (by simp [yes])]
      refine finishCursor l hu ?_ ?_ eq
      · rw [gu,gm,gg,gf,ge,gc,gb,ga]; exact last
      · rw [gu,gm,gg,gf,ge,gc]
        change gpr b 1 + 1 - 1 = _
        rw [BitVec.add_sub_cancel,bp]
    · rw [yes] at pg
      have hg : ObjAt s g tool 10 d 0x9de := by
        apply hb.move pg
        all_goals rw [gg,gf,ge,gc]; rfl
      rw [space,List.dropWhile_cons_of_pos yes]
      refine ih hg ?_ ?_ ?_ (pre := pre ++ [x]) (by rw [eq]; simp)
      · rw [gg,gf,ge,gc,gb,ga]; exact last
      · rw [gg,gf,ge,gc]; change gpr b 1 + 1 = _; rw [bp]; exact curStep s x xs
      · rw [gg,gf,ge,gc,gb,ga]; exact table

private theorem trailingStart (l : ObjectLayout s tool) (h : ObjAt s t tool 10 d 0x9c5)
    (last : gpr t 0 = objEnd s) (pos : gpr t 2 = objCur s d.rest)
    (prev : gpr t 1 + 1 = objCur s d.rest) :
    ArgsRun s (verdictFor d.out (space d.rest).isEmpty) := by
  obtain ⟨a,pa,ga,fa⟩ := x9c5 h.toSite.tracked
  obtain ⟨b,pb,gb⟩ := x9c8 pa
  rw [fa,pos,last,(curEnd _ _ (l.view h.writes).room).2,Bool.not_not] at pb
  cases eq : d.rest with
  | nil =>
    rw [eq] at pb
    have hb : ObjAt s b tool 10 d 0xa01 := h.move pb (by rw [gb,ga]) (by rw [gb,ga])
    have done := finishObject l hb (by rw [gb,ga,last])
    rw [eq] at done
    exact done
  | cons x xs =>
    rw [eq] at pb
    have hb : ObjAt s b tool 10 d 0x9ca := h.move pb (by rw [gb,ga]) (by rw [gb,ga])
    obtain ⟨rd,val⟩ := hb.head l eq (r := 2) (by rw [gb,ga,pos])
    obtain ⟨c,pc,gc⟩ := x9ca hb.toSite.tracked rd
    obtain ⟨e,pe,ge⟩ := x9cd pc
    have he : ObjAt s e tool 10 d 0x9d4 := hb.move pe (by rw [ge,gc]; rfl) (by rw [ge,gc]; rfl)
    have ea : gpr e 6 + (gpr e 2 <<< 0) + 0 = spaceAddr x := by
      rw [ge,gc,val]; exact tableAddr x
    obtain ⟨read,byte⟩ := (l.view he.writes).table x
    obtain ⟨f,pf,gf,ff⟩ := x9d4 pe (by rw [ea]; exact read)
    obtain ⟨g,pg,gg⟩ := x9d8 pf
    rw [ff,ea,byte,tableBit] at pg
    cases yes : readerSpace x
    · rw [yes] at pg
      have hg : ObjAt s g tool 10 d 0x9f4 := by
        apply hb.move pg
        all_goals rw [gg,gf,ge,gc]; rfl
      have addr : gpr g 5 + (-56#64) = slot s 56 := by rw [hg.bp]; rfl
      obtain ⟨m,pm,gm⟩ := x9f4 hg.toSite.tracked (by rw [addr]; exact (l.view hg.writes).cursor)
      obtain ⟨u,pu,gu⟩ := x9f8 pm
      have hu : ObjAt s u tool 10 d 0x9fd := hg.move pu (by rw [gu,gm]; rfl) (by rw [gu,gm]; rfl)
      rw [space,List.dropWhile_cons_of_neg (by simp [yes])]
      refine finishCursor l hu ?_ ?_ (pre := []) eq
      · rw [gu,gm,gg,gf,ge,gc,gb,ga]; exact last
      · rw [gu,gm,addr,(l.view hg.writes).pos (by decide),eq]; rfl
    · rw [yes] at pg
      obtain ⟨u,pu,gu⟩ := x9da pg
      have hu : ObjAt s u tool 10 d 0x9de := by
        apply hb.move pu
        all_goals rw [gu,gg,gf,ge,gc]; rfl
      rw [space,List.dropWhile_cons_of_pos yes]
      refine trailingLoop l hu ?_ ?_ ?_ (pre := [x]) eq
      · rw [gu,gg,gf,ge,gc,gb,ga]; exact last
      · rw [gu,gg,gf,ge,gc,gb,ga]
        change gpr t 1 + 2 = _
        rw [show (2 : Word) = 1 + 1 by decide,← BitVec.add_assoc,prev,eq,curStep]
      · rw [gu,gg,gf,ge]; rfl

omit [Bindings] in
private theorem closeEq (x : UInt8) (xs : Bytes) :
    closeObject (x::xs) = (if x = 125 then (space xs).isEmpty else false) := by
  unfold closeObject
  split
  · rename_i tail eq
    cases eq; rfl
  · rename_i ne
    split
    · rename_i eq; subst x; exact False.elim (ne _ rfl)
    · rfl

private theorem closeSteps (l : ObjectLayout s tool) (h : ObjAt s t tool 10 d 0x9a8) :
    ArgsRun s (verdictFor d.out (closeObject d.rest)) := by
  have addr : gpr t 5 + (-56#64) = slot s 56 := by rw [h.bp]; rfl
  obtain ⟨a,pa,ga⟩ := x9a8 h.toSite.tracked (by rw [addr]; exact (l.view h.writes).cursor)
  have ha : ObjAt s a tool 10 d 0x9ac := h.move pa (by rw [ga]; rfl) (by rw [ga]; rfl)
  have limit : gpr a 5 + (-48#64) = slot s 48 := by rw [ha.bp]; rfl
  obtain ⟨b,pb,gb⟩ := x9ac pa (by rw [limit]; exact (l.view ha.writes).limit)
  obtain ⟨c,pc,gc⟩ := x9b0 pb
  obtain ⟨e,pe,ge,fe⟩ := x9b3 pc
  obtain ⟨f,pf,gf⟩ := x9b6 pe
  have pos : gpr c 1 = objCur s d.rest := by rw [gc,gb,ga,addr,(l.view h.writes).pos (by decide)]; rfl
  have last : gpr c 0 = objEnd s := by rw [gc,gb,limit,(l.view ha.writes).endVal (by decide)]; rfl
  have zero : dword c 13 = 0 := by rw [dword,gc,BitVec.xor_self]; rfl
  rw [fe,pos,last,(curEnd _ _ (l.view h.writes).room).1] at pf
  cases eq : d.rest with
  | nil =>
    rw [eq] at pf
    have hf : ObjAt s f tool 10 d 0xa0c := by
      apply h.move pf
      all_goals rw [gf,ge,gc,gb,ga]; rfl
    exact hf.fail l (by rw [dword,gf,ge]; exact zero)
  | cons x xs =>
    rw [eq] at pf
    have hf : ObjAt s f tool 10 d 0x9b8 := by
      apply h.move pf
      all_goals rw [gf,ge,gc,gb,ga]; rfl
    obtain ⟨rd,val⟩ := hf.head l eq (r := 1) (by rw [gf,ge,pos])
    obtain ⟨g,pg,gg,fg⟩ := x9b8 hf.toSite.tracked rd
    obtain ⟨m,pm,gm⟩ := x9bb pg
    rw [fg,val,show (x.toBitVec == 125) = decide (x = 125) from octetEq x 125] at pm
    rw [closeEq]
    by_cases yes : x = 125
    · rw [decide_eq_true yes] at pm
      rw [ite_eq_left yes]
      obtain ⟨z,pz,gz⟩ := x9bd pm
      have hz : ObjAt s z tool 10 d 0x9c1 := hf.move pz (by rw [gz,gm,gg]; rfl) (by rw [gz,gm,gg]; rfl)
      have dest : gpr z 5 + (-56#64) = slot s 56 := by rw [hz.bp]; rfl
      obtain ⟨u,w⟩ := x9c1 hz.toSite (by rw [dest]; exact (l.view hz.writes).write _ (by decide))
      have p : gpr z 2 = objCur s xs := by rw [gz,gm,gg,gf,ge,pos,eq]; exact curStep _ _ _
      have hu := hz.consume l w dest (pre := [x]) eq p
      apply trailingStart l hu
      · rw [w.regs,gz,gm,gg,gf,ge]; exact last
      · rw [w.regs]; exact p
      · rw [w.regs,gz,gm,gg,gf,ge]; change gpr c 1 + 1 = _; rw [pos,eq]; exact curStep s x xs
    · rw [decide_eq_false yes] at pm
      rw [ite_eq_right yes]
      have hm : ObjAt s m tool 10 d 0xa0c := hf.move pm (by rw [gm,gg]) (by rw [gm,gg])
      exact hm.fail l (by rw [dword,gm,gg,gf,ge]; exact zero)

private structure StartRegs (s t : X86.State σ) : Prop where
  last : gpr t 0 = objEnd s
  first : gpr t 1 = gpr s 1
  second : gpr t 8 = gpr s 8
  value : gpr t 9 = gpr s 9

private structure InitRegs (s t : X86.State σ) (tool : Tool) : Prop extends StartRegs s t where
  want : dword t 11 = wanted tool
  tag : dword t 12 = tagWidth tool

private structure LoopRegs (t : X86.State σ) (tool : Tool) (seen : Mask) : Prop where
  want : dword t 11 = wanted tool
  tag : dword t 12 = tagWidth tool
  temp : gpr t 3 = tempPtr
  seenVal : dword t 15 = seen

omit [StackModel σ] in
private theorem objClear (l : ObjectLayout s tool) (h : ObjAt s t tool 2 d 0x59b)
    (regs : StartRegs s t) :
    ∃ u, ObjAt s u tool 5 d 0x5a6 ∧ gpr u = gpr t := by
  have a9 : gpr t 9 + 0 = gpr s 9 := by rw [regs.value]; exact BitVec.add_zero _
  obtain ⟨a,wa⟩ := x59b h.toSite (by rw [a9]; exact (l.view h.writes).clear _ (by decide))
  have ha := h.store l wa (level := 3) (next := d) (by rw [wa.mem,a9]; exact h.writes.value)
  have a8 : gpr a 8 + 0 = gpr s 8 := by rw [wa.regs,regs.second]; exact BitVec.add_zero _
  obtain ⟨b,wb⟩ := x59f ha.toSite (by rw [a8]; exact (l.view ha.writes).clear _ (by decide))
  have hb := ha.store l wb (level := 4) (next := d) (by rw [wb.mem,a8]; exact ha.writes.second)
  have a1 : gpr b 1 + 0 = gpr s 1 := by rw [wb.regs,wa.regs,regs.first]; exact BitVec.add_zero _
  obtain ⟨u,w⟩ := x5a3 hb.toSite (by rw [a1]; exact (l.view hb.writes).clear _ (by decide))
  exact ⟨u,hb.store l w (by rw [w.mem,a1]; exact hb.writes.first),by rw [w.regs,wb.regs,wa.regs]⟩

omit [StackModel σ] in
private theorem objBegin (l : ObjectLayout s tool) (txt : TextLayout s raw) (h : TracedAfterText s t 0x58c)
    (n : (dword s 2).toNat = raw.length) :
    ∃ u, ObjAt s u tool 5 (initialData raw) 0x5a6 ∧ StartRegs s u ∧ gpr u 6 = objCur s raw ∧
      gpr u 10 = BitVec.ofNat 64 raw.length ∧ (dword u 2).toNat = raw.length := by
  have ht : ObjAt s t tool 0 (initialData raw) 0x58c := by
    refine ⟨h.toSite,.ofLocal h.path,?_,h.sp,h.bp⟩
    rw [h.mem]
    exact .beginArgs n.symm (fun u eq => (txt.load u eq).2)
  have len : (dword t 2).setWidth 64 = (dword s 2).setWidth 64 := by rw [dword,h.keep 2 (by decide)]; rfl
  have width : (dword s 2).setWidth 64 = BitVec.ofNat 64 raw.length := by
    rw [← n,BitVec.ofNat_toNat]
  have ptr : gpr t 6 = objCur s raw := by
    rw [h.keep 6 (by decide),objCur,objEnd,width,BitVec.add_sub_cancel]
  have addr : gpr t 5 + (-56#64) = slot s 56 := by rw [ht.bp]; rfl
  obtain ⟨a,wa⟩ := x58c h.toSite (by rw [addr]; exact (l.view ht.writes).write _ (by decide))
  have ha := ht.store l wa (level := 1) (next := initialData raw) (by
    rw [wa.mem,addr,ptr]; exact ht.writes.start)
  obtain ⟨b,pb,gb⟩ := x590 ha.toSite.tracked
  obtain ⟨e,pe,ge⟩ := x593 pb
  have he : ObjAt s e tool 1 (initialData raw) 0x597 := by
    apply ha.move pe
    all_goals rw [ge,gb]; rfl
  have limit : gpr e 5 + (-48#64) = slot s 48 := by rw [he.bp]; rfl
  have last : gpr e 0 = objEnd s := by
    rw [ge,gb,wa.regs,BitVec.shiftLeft_zero]
    change gpr t 6 + (dword a 2).setWidth 64 + 0 = _
    rw [h.keep 6 (by decide),show dword a 2 = dword t 2 by rw [dword,wa.regs]; rfl,len]
    exact BitVec.add_zero _
  obtain ⟨f,wf⟩ := x597 he.toSite (by rw [limit]; exact (l.view he.writes).write _ (by decide))
  have hf := he.store l wf (level := 2) (next := initialData raw)
    (by rw [wf.mem,limit,last]; exact he.writes.limit)
  have regs : StartRegs s f := by
    constructor
    · rw [wf.regs,last]
    · rw [wf.regs,ge,gb,wa.regs]; exact h.keep 1 (by decide)
    · rw [wf.regs,ge,gb,wa.regs]; exact h.keep 8 (by decide)
    · rw [wf.regs,ge,gb,wa.regs]; exact h.keep 9 (by decide)
  obtain ⟨u,hu,gu⟩ := objClear l hf regs
  refine ⟨u,hu,⟨by rw [gu,regs.last],by rw [gu,regs.first],by rw [gu,regs.second],by rw [gu,regs.value]⟩,?_,?_,?_⟩
  · rw [gu,wf.regs,ge,gb,wa.regs]; exact ptr
  · rw [gu,wf.regs,ge,gb]
    change (dword a 2).setWidth 64 = _
    rw [dword,wa.regs,h.keep 2 (by decide)]; exact width
  · rw [dword,gu,wf.regs,ge,gb,wa.regs]
    change ((gpr t 2).setWidth 32).toNat = _
    rw [h.keep 2 (by decide)]; exact n

omit [Bindings] in
private theorem maskTests (tool : Tool) :
    (tagWidth tool == 2) = decide (tool.tag = 2) ∧ (tagWidth tool == 4) = decide (tool.tag = 4) ∧
      (tagWidth tool == 5) = decide (tool.tag = 5) := by cases tool <;> decide

omit [Bindings] in
private theorem calcWant (b : Bool) : (((((mergeGPR 8 (if b then 1 else 0) 0 <<< 1) + 1).setWidth 32).setWidth 64).setWidth 32) =
    (if b then 3 else 1) := by cases b <;> decide

omit [StackModel σ] in
private theorem wantSteps (l : ObjectLayout s tool) (h : ObjAt s t tool 5 d 0x5a6)
    (regs : StartRegs s t) :
    ∃ u, ObjAt s u tool 5 d 0x5ce ∧ InitRegs s u tool ∧
      gpr u 6 = gpr t 6 ∧ gpr u 10 = gpr t 10 ∧ dword u 2 = dword t 2 := by
  obtain ⟨a,pa,ga⟩ := x5a6 h.toSite.tracked
  have ha : ObjAt s a tool 5 d 0x5ac := h.move pa (by rw [ga]; rfl) (by rw [ga]; rfl)
  have addr : gpr a 5 + (-60#64) = slot s 60 := by rw [ha.bp]; rfl
  obtain ⟨b,pb,gb⟩ := x5ac pa (by rw [addr]; exact (l.view ha.writes).tag)
  have tag : dword b 12 = tagWidth tool := by
    rw [dword,gb,addr,(l.view ha.writes).tagVal]
    exact narrow32 _
  obtain ⟨c,pc,gc,fc⟩ := x5b0 pb
  obtain ⟨e,pe,ge⟩ := x5b4 pc
  rw [fc,tag,(maskTests tool).1] at pe
  have wide : ∀ u : X86.State σ, Cursor toolArgsCode t u 0x5ce → gpr u = gpr b →
      wanted tool = 3 → ObjAt s u tool 5 d 0x5ce ∧ InitRegs s u tool ∧
        gpr u 6 = gpr t 6 ∧ gpr u 10 = gpr t 10 ∧ dword u 2 = dword t 2 := by
    intro u pu gu want
    refine ⟨h.move pu ?_ ?_,⟨⟨?_,?_,?_,?_⟩,?_,?_⟩,?_,?_,?_⟩
    · rw [gu,gb,ga]; rfl
    · rw [gu,gb,ga]; rfl
    · rw [gu,gb,ga]; exact regs.last
    · rw [gu,gb,ga]; exact regs.first
    · rw [gu,gb,ga]; exact regs.second
    · rw [gu,gb,ga]; exact regs.value
    · rw [dword,gu,gb,ga,want]; rfl
    · rw [dword,gu]; exact tag
    · rw [gu,gb,ga]; rfl
    · rw [gu,gb,ga]; rfl
    · rw [dword,gu,gb,ga]; rfl
  by_cases two : tool.tag = 2
  · rw [decide_eq_true two] at pe
    exact ⟨e,wide e pe (ge.trans gc) (by rw [wanted,ite_eq_left (.inl two)])⟩
  rw [decide_eq_false two] at pe
  obtain ⟨f,pf,gf,ff⟩ := x5b6 pe
  obtain ⟨g,pg,gg⟩ := x5ba pf
  rw [ff,show dword e 12 = tagWidth tool by rw [dword,ge,gc]; exact tag,(maskTests tool).2.1] at pg
  by_cases four : tool.tag = 4
  · rw [decide_eq_true four] at pg
    exact ⟨g,wide g pg (by rw [gg,gf,ge,gc]) (by rw [wanted,ite_eq_left (.inr (.inl four))])⟩
  rw [decide_eq_false four] at pg
  obtain ⟨m,pm,gm⟩ := x5bc pg
  obtain ⟨z,pz,gz,fz⟩ := x5be pm
  obtain ⟨p,pp,gp⟩ := x5c2 pz
  obtain ⟨u,pu,gu⟩ := x5c6 pp
  rw [fz,show dword m 12 = tagWidth tool by rw [dword,gm,gg,gf,ge,gc]; exact tag,(maskTests tool).2.2] at gp
  refine ⟨u,h.move pu ?_ ?_,⟨⟨?_,?_,?_,?_⟩,?_,?_⟩,?_,?_,?_⟩
  · rw [gu,gp,gz,gm,gg,gf,ge,gc,gb,ga]; rfl
  · rw [gu,gp,gz,gm,gg,gf,ge,gc,gb,ga]; rfl
  · rw [gu,gp,gz,gm,gg,gf,ge,gc,gb,ga]; exact regs.last
  · rw [gu,gp,gz,gm,gg,gf,ge,gc,gb,ga]; exact regs.first
  · rw [gu,gp,gz,gm,gg,gf,ge,gc,gb,ga]; exact regs.second
  · rw [gu,gp,gz,gm,gg,gf,ge,gc,gb,ga]; exact regs.value
  · have want : wanted tool = if decide (tool.tag = 5) then 3 else 1 := by simp [wanted,two,four]
    rw [dword,gu,gp,gz,gm,BitVec.xor_self,want]
    exact calcWant _
  · rw [dword,gu,gp,gz,gm,gg,gf,ge,gc]; exact tag
  · rw [gu,gp,gz,gm,gg,gf,ge,gc,gb,ga]; rfl
  · rw [gu,gp,gz,gm,gg,gf,ge,gc,gb,ga]; rfl
  · rw [dword,gu,gp,gz,gm,gg,gf,ge,gc,gb,ga]; rfl

omit [Bindings] translation events [MemoryModel σ] [StackModel σ] [DataModel σ] in
private theorem InitRegs.keep (r : InitRegs s t tool) (same : ∀ j ∈ ([0,1,8,9,11,12] : List Reg),
    gpr u j = gpr t j) : InitRegs s u tool :=
  ⟨⟨(same 0 (by decide)).trans r.last,(same 1 (by decide)).trans r.first,
    (same 8 (by decide)).trans r.second,(same 9 (by decide)).trans r.value⟩,
    by rw [dword,same 11 (by decide)]; exact r.want,by rw [dword,same 12 (by decide)]; exact r.tag⟩

private def Leading (s : X86.State σ) (tool : Tool) (d : ObjData) (xs : Bytes) :=
  ∃ t, ObjAt s t tool 5 d 0x60f ∧ InitRegs s t tool ∧ gpr t 6 = objCur s (space xs)

omit [Bindings] in
private theorem decrLen (x : UInt8) (xs : Bytes) :
    BitVec.ofNat 64 (x::xs).length - 1 = BitVec.ofNat 64 xs.length := by
  rw [List.length_cons,BitVec.ofNat_add]
  exact BitVec.add_sub_cancel _ _

private theorem leadingLoop (l : ObjectLayout s tool) (h : ObjAt s t tool 5 d 0x5f0)
    (r : InitRegs s t tool) (eq : d.rest = pre ++ xs) (pos : gpr t 6 + 1 = objCur s xs)
    (cnt : gpr t 10 = BitVec.ofNat 64 xs.length) (table : gpr t 2 = 0x100003320) :
    Leading s tool d xs := by
  induction xs generalizing t pre with
  | nil =>
    obtain ⟨a,pa,ga,fa⟩ := x5f0 h.toSite.tracked
    obtain ⟨b,pb,gb⟩ := x5f3 pa
    rw [fa,cnt] at pb
    obtain ⟨u,pu,gu⟩ := x60c pb
    refine ⟨u,h.move pu ?_ ?_,r.keep ?_,?_⟩
    · rw [gu,gb,ga]; rfl
    · rw [gu,gb,ga]; rfl
    · intro j hj
      rw [gu,gb,ga]
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
      rcases hj with a | a | a | a | a | a <;> subst j <;> rfl
    · rw [gu,gb,ga,r.last]; change objEnd s = objCur s []; simp [objCur]
  | cons x xs ih =>
    obtain ⟨a,pa,ga,fa⟩ := x5f0 h.toSite.tracked
    obtain ⟨b,pb,gb⟩ := x5f3 pa
    have small := Nat.lt_of_le_of_lt (h.suffix l eq).2 (objEnd s).isLt
    rw [fa,cnt,countNonzero (by simp) small] at pb
    obtain ⟨c,pc,gc⟩ := x5f5 pb
    have hc : ObjAt s c tool 5 d 0x5f8 := h.move pc (by rw [gc,gb,ga]; rfl) (by rw [gc,gb,ga]; rfl)
    have src := (hc.suffix l eq).1
    have ptr : gpr c 6 = objCur s (x::xs) := by rw [gc,gb,ga,pos]; rfl
    rw [← ptr] at src
    obtain ⟨e,pe,ge⟩ := x5f8 pc (readFirst src).1
    obtain ⟨f,pf,gf⟩ := x5fb pe
    have hf : ObjAt s f tool 5 d 0x5fe := by
      apply h.move pf
      all_goals rw [gf,ge,gc,gb,ga]; rfl
    have ea : gpr f 7 + (gpr f 2 <<< 0) + 0 = spaceAddr x := by
      rw [gf,ge,(readFirst src).2,gc,gb,ga]
      change x.toBitVec.setWidth 64 + (gpr t 2 <<< 0) + 0 = _
      rw [table]; exact tableAddr x
    obtain ⟨rd,val⟩ := (l.view hf.writes).table x
    obtain ⟨g,pg,gg,fg⟩ := x5fe pf (by rw [ea]; exact rd)
    obtain ⟨m,pm,gm⟩ := x602 pg
    rw [fg,ea,val,tableBit,Bool.not_not] at pm
    have rm : InitRegs s m tool := by
      apply r.keep
      intro j hj
      rw [gm,gg,gf,ge,gc,gb,ga]
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
      rcases hj with z | z | z | z | z | z <;> subst j <;> rfl
    have p : gpr m 6 = objCur s (x::xs) := by rw [gm,gg,gf,ge]; exact ptr
    cases yes : readerSpace x
    · rw [yes] at pm
      obtain ⟨u,pu,gu⟩ := x604 pm
      have hu : ObjAt s u tool 5 d 0x60f := by
        apply h.move pu
        all_goals rw [gu,gm,gg,gf,ge,gc,gb,ga]; rfl
      exact ⟨u,hu,rm.keep (by intro j _; rw [gu]),by rw [gu,p,space,List.dropWhile_cons_of_neg (by simp [yes])]⟩
    · rw [yes] at pm
      have hm : ObjAt s m tool 5 d 0x5f0 := by
        apply h.move pm
        all_goals rw [gm,gg,gf,ge,gc,gb,ga]; rfl
      have next : Leading s tool d xs := by
        refine ih hm rm (pre := pre ++ [x]) (by rw [eq]; simp) (by rw [p,curStep]) ?_ ?_
        · rw [gm,gg,gf,ge,gc,gb,ga]
          change gpr t 10 - 1 = _
          rw [cnt,decrLen]
        · rw [gm,gg,gf,ge,gc,gb,ga]; exact table
      unfold Leading at next ⊢
      rw [space,List.dropWhile_cons_of_pos yes]
      exact next

omit [Bindings] in
private theorem spaceSuffix (xs : Bytes) : ∃ pre, xs = pre ++ space xs := by
  exact ⟨xs.takeWhile readerSpace,(List.takeWhile_append_dropWhile ..).symm⟩

private theorem leadingRead (l : ObjectLayout s tool) (h : ObjAt s t tool 5 d 0x5ce)
    (r : InitRegs s t tool) (eq : d.rest = x::xs) (ptr : gpr t 6 = objCur s d.rest)
    (n : gpr t 10 = BitVec.ofNat 64 d.rest.length) (len : (dword t 2).toNat = d.rest.length) :
    Leading s tool d d.rest := by
  obtain ⟨a,pa,ga,fa⟩ := x5ce h.toSite.tracked
  obtain ⟨b,pb,gb⟩ := x5d0 pa
  have nz : dword t 2 ≠ 0 := by intro e; rw [e,eq] at len; simp at len
  rw [fa,beq_eq_false_iff_ne.mpr nz] at pb
  have hb : ObjAt s b tool 5 d 0x5d2 := h.move pb (by rw [gb,ga]) (by rw [gb,ga])
  obtain ⟨rd,val⟩ := hb.head l eq (r := 6) (by rw [gb,ga,ptr])
  obtain ⟨c,pc,gc⟩ := x5d2 pb rd
  obtain ⟨e,pe,ge⟩ := x5d5 pc
  have he : ObjAt s e tool 5 d 0x5dc := h.move pe (by rw [ge,gc,gb,ga]; rfl) (by rw [ge,gc,gb,ga]; rfl)
  have ea : gpr e 7 + (gpr e 2 <<< 0) + 0 = spaceAddr x := by
    rw [ge,gc,val]; exact tableAddr x
  obtain ⟨read,byte⟩ := (l.view he.writes).table x
  obtain ⟨f,pf,gf,ff⟩ := x5dc pe (by rw [ea]; exact read)
  obtain ⟨g,pg,gg⟩ := x5e0 pf
  rw [ff,ea,byte,tableBit] at pg
  rw [eq]
  cases yes : readerSpace x
  · rw [yes] at pg
    have hg : ObjAt s g tool 5 d 0x606 := by
      apply h.move pg
      all_goals rw [gg,gf,ge,gc,gb,ga]; rfl
    have addr : gpr g 5 + (-56#64) = slot s 56 := by rw [hg.bp]; rfl
    obtain ⟨m,pm,gm⟩ := x606 hg.toSite.tracked (by rw [addr]; exact (l.view hg.writes).cursor)
    obtain ⟨u,pu,gu⟩ := x60a pm
    have hu : ObjAt s u tool 5 d 0x60f := hg.move pu (by rw [gu,gm]; rfl) (by rw [gu,gm]; rfl)
    refine ⟨u,hu,r.keep ?_,?_⟩
    · intro j hj
      rw [gu,gm,gg,gf,ge,gc,gb,ga]
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
      rcases hj with z | z | z | z | z | z <;> subst j <;> rfl
    · rw [gu,gm,addr,(l.view hg.writes).pos (by decide),eq,space,List.dropWhile_cons_of_neg (by simp [yes])]
      rfl
  · rw [yes] at pg
    obtain ⟨m,pm,gm⟩ := x5e2 pg
    obtain ⟨u,pu,gu⟩ := x5e5 pm
    have hu : ObjAt s u tool 5 d 0x5f0 := by
      apply h.move pu
      all_goals rw [gu,gm,gg,gf,ge,gc,gb,ga]; rfl
    have ru : InitRegs s u tool := by
      apply r.keep
      intro j hj
      rw [gu,gm,gg,gf,ge,gc,gb,ga]
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
      rcases hj with z | z | z | z | z | z <;> subst j <;> rfl
    unfold Leading
    rw [space,List.dropWhile_cons_of_pos yes]
    refine leadingLoop l hu ru (pre := [x]) eq ?_ ?_ ?_
    · rw [gu,gm,gg,gf,ge,gc,gb,ga]
      change gpr t 6 + 1 = _
      rw [ptr,eq,curStep]
    · rw [gu,gm,gg,gf,ge,gc,gb,ga]
      change gpr t 10 - 1 = _
      rw [n,eq,decrLen]
    · rw [gu,gm,gg,gf,ge]; rfl

private theorem leadingSteps (l : ObjectLayout s tool) (txt : TextLayout s (x::xs))
    (h : TracedAfterText s t 0x58c) (n : (dword s 2).toNat = (x::xs).length) :
    ∃ u, ObjAt s u tool 5 (initialData (space (x::xs))) 0x613 ∧ InitRegs s u tool := by
  obtain ⟨a,ha,ra,ptr,cnt,len⟩ := objBegin l txt h n
  obtain ⟨b,hb,rb,v6,v10,v2⟩ := wantSteps l ha ra
  obtain ⟨c,hc,rc,pos⟩ := leadingRead l hb rb (x := x) (xs := xs) rfl
    (v6.trans ptr) (v10.trans cnt) (by rw [v2]; exact len)
  have addr : gpr c 5 + (-56#64) = slot s 56 := by rw [hc.bp]; rfl
  obtain ⟨u,w⟩ := x60f hc.toSite (by rw [addr]; exact (l.view hc.writes).write _ (by decide))
  obtain ⟨pre,eq⟩ := spaceSuffix (x::xs)
  exact ⟨u,hc.consume l w addr eq pos,rc.keep (by intro j _; rw [w.regs])⟩

omit [StackModel σ] in
private theorem saveSchema (l : ObjectLayout s tool) (h : ObjAt s t tool 7 d 0x63b)
    (r : InitRegs s t tool) :
    ∃ u, ObjAt s u tool 10 d 0x670 ∧ LoopRegs u tool 0 := by
  obtain ⟨a,pa,ga,fa⟩ := x63b h.toSite.tracked
  obtain ⟨b,pb,gb,fb⟩ := x63f pa
  obtain ⟨c,pc,gc,fc⟩ := x646 pb
  obtain ⟨e,pe,ge⟩ := x64d pc
  have he : ObjAt s e tool 7 d 0x651 := by
    apply h.move pe
    all_goals rw [ge,gc,gb,ga]; rfl
  have key : gpr e 2 = primaryAddr tool := by
    rw [ge,fc,fb,fa,r.tag,(maskTests tool).2.2,gc,gb,primaryAddr]
    by_cases yes : tool.tag = 5
    · rw [decide_eq_true yes,ite_eq_left yes]; rfl
    · rw [decide_eq_false yes,ite_eq_right yes]; rfl
  have addr : gpr e 5 + (-120#64) = slot s 120 := by rw [he.bp]; rfl
  obtain ⟨f,wf⟩ := x651 he.toSite (by rw [addr]; exact (l.view he.writes).write _ (by decide))
  have hf := he.store l wf (level := 8) (next := d) (by rw [wf.mem,addr,key]; exact he.writes.saveKey)
  obtain ⟨g,pg,gg⟩ := x655 hf.toSite.tracked
  obtain ⟨m,pm,gm⟩ := x658 pg
  have hm : ObjAt s m tool 8 d 0x65f := hf.move pm (by rw [gm,gg]; rfl) (by rw [gm,gg]; rfl)
  have dest : gpr m 5 + (-96#64) = slot s 96 := by rw [hm.bp]; rfl
  have first : gpr m 1 = gpr s 1 := by rw [gm,gg,wf.regs,ge,gc,gb,ga]; exact r.first
  obtain ⟨z,wz⟩ := x65f hm.toSite (by rw [dest]; exact (l.view hm.writes).write _ (by decide))
  have hz := hm.store l wz (level := 9) (next := d) (by rw [wz.mem,dest,first]; exact hm.writes.saveFirst)
  have k : gpr z 5 + (-64#64) = slot s 64 := by rw [hz.bp]; rfl
  have want : dword z 11 = wanted tool := by rw [dword,wz.regs,gm,gg,wf.regs,ge,gc,gb,ga]; exact r.want
  obtain ⟨p,wp⟩ := x663 hz.toSite (by rw [k]; exact (l.view hz.writes).wantWrite)
  have hp := hz.store l wp (level := 10) (next := d) (by rw [wp.mem,k,want]; exact hz.writes.saveWant)
  obtain ⟨u,pu,gu⟩ := x667 hp.toSite.tracked
  refine ⟨u,hp.move pu (by rw [gu]) (by rw [gu]),⟨?_,?_,?_,?_⟩⟩
  · rw [dword,gu,wp.regs]; exact want
  · rw [dword,gu,wp.regs,wz.regs,gm,gg,wf.regs,ge,gc,gb,ga]; exact r.tag
  · rw [gu,wp.regs,wz.regs,gm]; rfl
  · rw [dword,gu,wp.regs,wz.regs,gm,gg,BitVec.xor_self]; rfl

private def FieldsRun (s : X86.State σ) (tool : Tool) :=
  ∀ {u : X86.State σ} {xs}, ObjAt s u tool 10 (initialData xs) 0x670 →
    LoopRegs u tool 0 → ArgsRun s ((fieldList xs).bind (marked tool))

private theorem openBrace (l : ObjectLayout s tool) (h : ObjAt s t tool 5 (initialData xs) 0x613)
    (r : InitRegs s t tool) (fields : FieldsRun s tool) :
    ArgsRun s ((match xs with | 123 :: tail => fieldList tail | _ => none).bind (marked tool)) := by
  have addr : gpr t 5 + (-56#64) = slot s 56 := by rw [h.bp]; rfl
  obtain ⟨a,pa,ga⟩ := x613 h.toSite.tracked (by rw [addr]; exact (l.view h.writes).cursor)
  obtain ⟨b,pb,gb⟩ := x617 pa
  obtain ⟨c,pc,gc,fc⟩ := x61a pb
  obtain ⟨e,pe,ge⟩ := x61d pc
  have pos : gpr b 2 = objCur s xs := by rw [gb,ga,addr,(l.view h.writes).pos (by decide)]; rfl
  have last : gpr b 0 = objEnd s := by rw [gb,ga]; exact r.last
  have zero : dword b 13 = 0 := by rw [dword,gb,BitVec.xor_self]; rfl
  rw [fc,pos,last,(curEnd s xs (l.view h.writes).room).1] at pe
  cases xs with
  | nil =>
    have he : ObjAt s e tool 5 (initialData []) 0xa0c := by
      apply h.move pe
      all_goals rw [ge,gc,gb,ga]; rfl
    exact he.fail l (by rw [dword,ge,gc]; exact zero)
  | cons x xs =>
    have he : ObjAt s e tool 5 (initialData (x::xs)) 0x623 := by
      apply h.move pe
      all_goals rw [ge,gc,gb,ga]; rfl
    have a8 : gpr e 5 + (-104#64) = slot s 104 := by rw [he.bp]; rfl
    have s8 : gpr e 8 = gpr s 8 := by rw [ge,gc,gb,ga]; exact r.second
    obtain ⟨f,wf⟩ := x623 he.toSite (by rw [a8]; exact (l.view he.writes).write _ (by decide))
    have hf := he.store l wf (level := 6) (next := initialData (x::xs))
      (by rw [wf.mem,a8,s8]; exact he.writes.saveSecond)
    have a9 : gpr f 5 + (-112#64) = slot s 112 := by rw [hf.bp]; rfl
    have s9 : gpr f 9 = gpr s 9 := by rw [wf.regs,ge,gc,gb,ga]; exact r.value
    obtain ⟨g,wg⟩ := x627 hf.toSite (by rw [a9]; exact (l.view hf.writes).write _ (by decide))
    have hg := hf.store l wg (level := 7) (next := initialData (x::xs))
      (by rw [wg.mem,a9,s9]; exact hf.writes.saveValue)
    obtain ⟨rd,val⟩ := hg.head l (x := x) (xs := xs) rfl (r := 2) (by rw [wg.regs,wf.regs,ge,gc,pos]; rfl)
    obtain ⟨m,pm,gm,fm⟩ := x62b hg.toSite.tracked rd
    obtain ⟨p,pp,gp⟩ := x62e pm
    rw [fm,val,show (x.toBitVec == 123) = decide (x = 123) from octetEq x 123] at pp
    by_cases hit : x = 123
    · rw [decide_eq_true hit] at pp
      subst x
      obtain ⟨z,pz,gz⟩ := x634 pp
      have hz : ObjAt s z tool 7 (initialData (123::xs)) 0x637 := by
        apply hg.move pz
        all_goals rw [gz,gp,gm]; rfl
      have dest : gpr z 5 + (-56#64) = slot s 56 := by rw [hz.bp]; rfl
      have ptr : gpr z 2 = objCur s xs := by rw [gz,gp,gm,wg.regs,wf.regs,ge,gc,pos]; exact curStep s 123 xs
      obtain ⟨u,w⟩ := x637 hz.toSite (by rw [dest]; exact (l.view hz.writes).write _ (by decide))
      have hu := hz.consume l w dest (pre := [123]) (xs := xs) rfl ptr
      have ru : InitRegs s u tool := by
        apply r.keep
        intro j hj
        rw [w.regs,gz,gp,gm,wg.regs,wf.regs,ge,gc,gb,ga]
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
        rcases hj with y | y | y | y | y | y <;> subst j <;> rfl
      obtain ⟨v,hv,rv⟩ := saveSchema l hu ru
      exact fields hv rv
    · rw [decide_eq_false hit] at pp
      have hp : ObjAt s p tool 7 (initialData (x::xs)) 0xa0c :=
        hg.move pp (by rw [gp,gm]) (by rw [gp,gm])
      have bad := hp.fail l (by rw [dword,gp,gm,wg.regs,wf.regs,ge,gc]; exact zero)
      split
      · rename_i tail eq
        cases eq; contradiction
      · exact bad

private def FieldExit (s : X86.State σ) (tool : Tool) (xs : Bytes) : Option (Mask × Buffers) → Prop
  | none => ArgsRun s none
  | some (seen,out) => ∃ u tmp, ObjAt s u tool 10 ⟨xs,tmp,out⟩ 0x670 ∧ LoopRegs u tool seen

private theorem tailJump (l : ObjectLayout s tool) (h : ObjAt s t tool 10 d 0x77e)
    (zero : dword t 13 = 0) :
    FieldExit s tool d.rest (if octet t 12 == 0 then none else some (dword t 3,d.out)) := by
  obtain ⟨a,pa,ga⟩ := x77e h.toSite.tracked
  obtain ⟨b,pb,gb,fb⟩ := x781 pa
  have hb : ObjAt s b tool 10 d 0x784 := h.move pb (by rw [gb,ga]; rfl) (by rw [gb,ga]; rfl)
  have addr : gpr b 5 + (-60#64) = slot s 60 := by rw [hb.bp]; rfl
  obtain ⟨c,pc,gc,fc⟩ := x784 pb (by rw [addr]; exact (l.view hb.writes).tag)
  have hc : ObjAt s c tool 10 d 0x788 := h.move pc (by rw [gc,gb,ga]; rfl) (by rw [gc,gb,ga]; rfl)
  have ptr : gpr c 5 + (-64#64) = slot s 64 := by rw [hc.bp]; rfl
  obtain ⟨e,pe,ge,fe⟩ := x788 pc (by rw [ptr]; exact (l.view hc.writes).want)
  obtain ⟨f,pf,gf,ff⟩ := x78c pe
  obtain ⟨g,pg,gg⟩ := x793 pf
  rw [ff,fe,fc,fb,show octet a 12 = octet t 12 by rw [octet,ga]; rfl] at pg
  cases bad : (octet t 12 == 0)
  · rw [bad] at pg
    have hg : ObjAt s g tool 10 d 0x670 := by
      apply h.move pg
      all_goals rw [gg,gf,ge,gc,gb,ga]; rfl
    refine ⟨g,d.temp,hg,⟨?_,?_,?_,?_⟩⟩
    · rw [dword,gg,gf,ge,ptr,(l.view hc.writes).wantVal rfl]; exact narrow32 _
    · rw [dword,gg,gf,ge,gc,addr,(l.view hb.writes).tagVal]; exact narrow32 _
    · rw [gg,gf]; rfl
    · rw [dword,gg,gf,ge,gc,gb,ga]; exact narrow32 _
  · rw [bad] at pg
    obtain ⟨u,pu,gu⟩ := x799 pg
    have hu : ObjAt s u tool 10 d 0xa0c := by
      apply h.move pu
      all_goals rw [gu,gg,gf,ge,gc,gb,ga]; rfl
    exact hu.fail l (by rw [dword,gu,gg,gf,ge,gc,gb,ga]; exact zero)

private theorem fieldOK (l : ObjectLayout s tool) (h : ObjAt s t tool 10 d 0x769)
    (zero : dword t 13 = 0) (mask : dword t 3 = seen) : FieldExit s tool d.rest (some (seen,d.out)) := by
  obtain ⟨a,pa,ga⟩ := x769 h.toSite.tracked
  obtain ⟨u,pu,gu⟩ := x76c pa
  have hu : ObjAt s u tool 10 d 0x77e := h.move pu (by rw [gu,ga]; rfl) (by rw [gu,ga]; rfl)
  have val := tailJump l hu (by rw [dword,gu,ga]; exact zero)
  rw [show octet u 12 = 1 by rw [octet,gu,ga]; exact setWidth_mergeGPR8 _ _,
    show dword u 3 = seen by rw [dword,gu,ga]; exact mask] at val
  exact val

private theorem fieldBad (l : ObjectLayout s tool) (h : ObjAt s t tool 10 d 0x77e)
    (zero : dword t 13 = 0) (no : octet t 12 = 0) : ArgsRun s none := by
  have val := tailJump l h zero
  rw [no] at val
  exact val

private theorem fieldUnknown (l : ObjectLayout s tool) (h : ObjAt s t tool 10 d 0x778)
    (zero : dword t 13 = 0) : ArgsRun s none := by
  obtain ⟨a,pa,ga⟩ := x778 h.toSite.tracked
  obtain ⟨u,pu,gu⟩ := x77b pa
  have hu : ObjAt s u tool 10 d 0x77e := h.move pu (by rw [gu,ga]; rfl) (by rw [gu,ga]; rfl)
  exact fieldBad l hu (by rw [dword,gu,ga]; exact zero) (by rw [octet,gu,ga,BitVec.xor_self]; rfl)

omit [Bindings] in
private theorem destBound {dest input buf : Bytes} {allow : Bool} (eq : pathBytes allow input = some dest)
    (shape : dest = buf ++ [0]) : buf.length < 256 := by
  unfold pathBytes at eq
  split at eq
  · contradiction
  · obtain ⟨res,_,done⟩ := Option.bind_eq_some_iff.mp eq
    split at done
    · contradiction
    · rename_i good
      have len : res.length < 256 := by
        by_cases low : res.length < 256
        · exact low
        · have hi : res.length ≥ 256 := by omega
          simp [hi] at good
      cases done
      have same := congrArg List.length shape
      simp only [List.length_append] at same
      omega

private theorem pathField (l : ObjectLayout s tool) (h : ObjAt s t tool 10 d 0x7c1)
    (zero : dword t 13 = 0) (no : dword t 12 = 0) (mask : dword t 3 = seen)
    (dst : gpr t 0 = pathAddr s second) (eq : d.temp = v ++ [0]) (nz : 0 ∉ v) :
    FieldExit s tool d.rest ((pathBytes (tool.tag == 0) v).map
      (fun dest => (seen,putPath d.out second dest))) := by
  have frame : PathFrame s t t.external second := ⟨h.sp,h.bp,rfl,dst⟩
  obtain ⟨u,_,_,exit⟩ := path_steps (l.path h.writes frame eq nz) h.toSite no
  have sp := exit.sp.trans h.sp
  have bp := exit.bp.trans h.bp
  have z : dword u 13 = 0 := by rw [dword,exit.hold]; exact zero
  cases hp : pathBytes (tool.tag == 0) v with
  | none =>
    rw [hp] at exit
    have writes : ArgWrites s tool 10 d u.external := by
      rcases exit.memory with same | ⟨buf,wr⟩
      · rw [same]; exact h.writes
      · exact h.writes.pathError frame eq nz wr
    have hu : ObjAt s u tool 10 d 0x77e := ⟨exit.site,h.walk.join exit.route,writes,sp,bp⟩
    exact fieldBad l hu z (by rw [octet,exit.flag]; rfl)
  | some dest =>
    rw [hp] at exit
    obtain ⟨buf,shape,w⟩ := exit.memory.2
    have writes := h.writes.pathOK frame eq nz (destBound hp shape) w
    rw [shape]
    have hu : ObjAt s u tool 10 {d with out := putPath d.out second (buf ++ [0])} 0x769 :=
      ⟨exit.site,h.walk.join exit.route,writes,sp,bp⟩
    exact fieldOK l hu z (by rw [dword,exit.bx]; exact mask)

private def ValueRun (s : X86.State σ) (tool : Tool) (d : ObjData) (seen : Mask) (second : Bool) :=
  match (string d.rest).result with
  | none => ArgsRun s none
  | some (v,tail) => FieldExit s tool tail ((storeValue tool d.out second v).map (fun o => (seen,o)))

private theorem chooseDestination (l : ObjectLayout s tool) (h : ObjAt s t tool 10 d 0x7b5)
    (zero : dword t 13 = 0) (no : dword t 12 = 0) (mask : dword t 3 = seen)
    (which : (!(dword t 14 == 0)) = second) (eq : d.temp = v ++ [0]) (nz : 0 ∉ v) :
    FieldExit s tool d.rest ((pathBytes (tool.tag == 0) v).map
      (fun dest => (seen,putPath d.out second dest))) := by
  obtain ⟨a,pa,ga,fa⟩ := x7b5 h.toSite.tracked
  have ha : ObjAt s a tool 10 d 0x7b8 := h.move pa (by rw [ga]) (by rw [ga])
  have ad : gpr a 5 + (-96#64) = slot s 96 := by rw [ha.bp]; rfl
  obtain ⟨b,pb,gb,fb⟩ := x7b8 pa (by rw [ad]; exact (l.view ha.writes).first)
  have hb : ObjAt s b tool 10 d 0x7bc := h.move pb (by rw [gb,ga]; rfl) (by rw [gb,ga]; rfl)
  have bd : gpr b 5 + (-104#64) = slot s 104 := by rw [hb.bp]; rfl
  obtain ⟨u,pu,gu⟩ := x7bc pb (by rw [bd]; exact (l.view hb.writes).second)
  have hu : ObjAt s u tool 10 d 0x7c1 := h.move pu (by rw [gu,gb,ga]; rfl) (by rw [gu,gb,ga]; rfl)
  have dst : gpr u 0 = pathAddr s second := by
    rw [gu,fb,fa,which,bd,(l.view hb.writes).secondVal rfl,gb,ad,(l.view ha.writes).firstVal rfl]; rfl
  exact pathField l hu (by rw [dword,gu,gb,ga]; exact zero) (by rw [dword,gu,gb,ga]; exact no)
    (by rw [dword,gu,gb,ga]; exact mask) dst eq nz

private theorem valuePath (l : ObjectLayout s tool) (h : ObjAt s t tool 10 d 0x79e)
    (zero : dword t 13 = 0) (mask : dword t 3 = seen)
    (which : (!(dword t 14 == 0)) = second) (mode : (second && tool.tag != 5) = false) :
    ValueRun s tool d seen second := by
  obtain ⟨a,pa,ga⟩ := x79e h.toSite.tracked
  obtain ⟨b,pb,gb⟩ := x7a2 pa
  have hb : ObjAt s b tool 10 d 0x7a9 := h.move pb (by rw [gb,ga]; rfl) (by rw [gb,ga]; rfl)
  obtain ⟨c,push⟩ := ToolsTrace.direct hb.toSite (hb.push l) 0xa30 0x7ae 0x282 rfl rfl rfl rfl (by decide)
  have src : gpr c 7 = slot s 56 := by rw [push.keep 7 (by decide),gb,ga,h.bp]; rfl
  have dst : gpr c 6 = stringAddr s false := by rw [push.keep 6 (by decide),gb]; rfl
  obtain ⟨e,he,keep,val⟩ := readString l hb push src dst
  obtain ⟨f,pf,gf⟩ := x7ae he.toSite.tracked
  obtain ⟨g,pg,gg,fg⟩ := x7b1 pf
  obtain ⟨u,pu,gu⟩ := x7b3 pg
  rw [fg,show dword f 0 = dword e 0 by rw [dword,gf]; rfl,val] at pu
  have z : dword u 13 = 0 := by
    rw [dword,gu,gg,gf]; change (gpr e 13).setWidth 32 = _
    rw [keep 13 (by decide),gb,ga]; exact zero
  have no : gpr u 12 = 0 := by rw [gu,gg,gf,BitVec.xor_self]; rfl
  unfold ValueRun StringRun.result
  cases good : (string d.rest).success
  · rw [good] at pu
    have hu : ObjAt s u tool 10 (afterString d false) 0x77e := by
      apply he.move pu
      all_goals rw [gu,gg,gf]; rfl
    exact fieldBad l hu z (by rw [octet,no]; rfl)
  · rw [good] at pu
    have hu : ObjAt s u tool 10 (afterString d false) 0x7b5 := by
      apply he.move pu
      all_goals rw [gu,gg,gf]; rfl
    have result : (string d.rest).result = some ((string d.rest).payload,(string d.rest).rest) := by
      rw [StringRun.result,good]; rfl
    obtain ⟨stores,nz,_⟩ := string_success result
    have p : (!(dword u 14 == 0)) = second := by
      rw [dword,gu,gg,gf]
      change (!((gpr e 14).setWidth 32 == 0)) = _
      rw [keep 14 (by decide),gb,ga]; exact which
    have n : dword u 3 = seen := by
      rw [dword,gu,gg,gf]; change (gpr e 3).setWidth 32 = _
      rw [keep 3 (by decide),gb,ga]; exact mask
    have run := chooseDestination l hu z (by rw [dword,no]; rfl) n p stores nz
    simp only [ite_true,storeValue,mode,Bool.false_eq_true,ite_false,Option.map_map]
    exact run

private theorem valueText (l : ObjectLayout s tool) (h : ObjAt s t tool 10 d 0x754)
    (zero : dword t 13 = 0) (mask : dword t 3 = seen) (mode : tool.tag ≠ 5) :
    ValueRun s tool d seen true := by
  obtain ⟨a,pa,ga⟩ := x754 h.toSite.tracked
  have ha : ObjAt s a tool 10 d 0x758 := h.move pa (by rw [ga]; rfl) (by rw [ga]; rfl)
  have addr : gpr a 5 + (-112#64) = slot s 112 := by rw [ha.bp]; rfl
  obtain ⟨b,pb,gb⟩ := x758 pa (by rw [addr]; exact (l.view ha.writes).value)
  have hb : ObjAt s b tool 10 d 0x75c := h.move pb (by rw [gb,ga]; rfl) (by rw [gb,ga]; rfl)
  obtain ⟨c,push⟩ := ToolsTrace.direct hb.toSite (hb.push l) 0xa30 0x761 0x2cf rfl rfl rfl rfl (by decide)
  have src : gpr c 7 = slot s 56 := by rw [push.keep 7 (by decide),gb,ga,h.bp]; rfl
  have dst : gpr c 6 = stringAddr s true := by
    rw [push.keep 6 (by decide),gb,addr,(l.view ha.writes).valueVal rfl]; rfl
  obtain ⟨e,he,keep,val⟩ := readString l hb push src dst
  obtain ⟨f,pf,gf,ff⟩ := x761 he.toSite.tracked
  obtain ⟨g,pg,gg⟩ := x763 pf
  rw [ff,val] at pg
  have z : dword g 13 = 0 := by rw [dword,gg,gf,keep 13 (by decide),gb,ga]; exact zero
  unfold ValueRun StringRun.result
  cases good : (string d.rest).success
  · rw [good] at pg
    obtain ⟨m,pm,gm⟩ := clearPathFlag_traced pg
    obtain ⟨u,pu,gu⟩ := jumpFieldTail_traced pm
    have hu : ObjAt s u tool 10 (afterString d true) 0x77e := by
      apply he.move pu
      all_goals rw [gu,gm,gg,gf]; rfl
    exact fieldBad l hu (by rw [dword,gu,gm]; exact z) (by rw [octet,gu,gm,BitVec.xor_self]; rfl)
  · rw [good] at pg
    have hg : ObjAt s g tool 10 (afterString d true) 0x769 := he.move pg (by rw [gg,gf]) (by rw [gg,gf])
    have run := fieldOK l hg z (seen := seen) (by rw [dword,gg,gf,keep 3 (by decide),gb,ga]; exact mask)
    simp only [afterString,ite_true,StringRun.stores,good] at run
    simp only [ite_true,storeValue,bne_iff_ne.mpr mode,Bool.and_self,Option.map_some]
    exact run

private structure KeyRegs (t : X86.State σ) (tool : Tool) (seen : Mask) : Prop where
  zero : dword t 13 = 0
  tag : dword t 12 = tagWidth tool
  mask : dword t 15 = seen

private theorem routeValue (l : ObjectLayout s tool) (h : ObjAt s t tool 10 d 0x746)
    (r : KeyRegs t tool seen) (bit : dword t 3 = slotBit second)
    (which : (!(dword t 14 == 0)) = second) :
    ValueRun s tool d (slotBit second ||| seen) second := by
  obtain ⟨a,pa,ga⟩ := x746 h.toSite.tracked
  obtain ⟨b,pb,gb,fb⟩ := x749 pa
  obtain ⟨c,pc,gc⟩ := x74d pb
  rw [fb,show dword a 12 = tagWidth tool by rw [dword,ga]; exact r.tag,(maskTests tool).2.2] at pc
  have mask : dword c 3 = (slotBit second ||| seen) := by
    rw [dword,gc,gb,ga,bit,r.mask]; exact narrow32 _
  have zero : dword c 13 = 0 := by rw [dword,gc,gb,ga]; exact r.zero
  have cmp : (!(dword c 14 == 0)) = second := by rw [dword,gc,gb,ga]; exact which
  by_cases ren : tool.tag = 5
  · rw [decide_eq_true ren] at pc
    have hc : ObjAt s c tool 10 d 0x79e := h.move pc (by rw [gc,gb,ga]; rfl) (by rw [gc,gb,ga]; rfl)
    exact valuePath l hc zero mask cmp (by simp [ren])
  · rw [decide_eq_false ren] at pc
    obtain ⟨e,pe,ge,fe⟩ := x74f pc
    obtain ⟨u,pu,gu⟩ := x752 pe
    rw [fe,show (dword c 14 == 0) = !second by rw [← cmp,Bool.not_not]] at pu
    cases second
    · have hu : ObjAt s u tool 10 d 0x79e := h.move pu (by rw [gu,ge,gc,gb,ga]; rfl) (by rw [gu,ge,gc,gb,ga]; rfl)
      exact valuePath l hu (by rw [dword,gu,ge]; exact zero) (by rw [dword,gu,ge]; exact mask)
        (by rw [dword,gu,ge]; exact cmp) rfl
    · have hu : ObjAt s u tool 10 d 0x754 := h.move pu (by rw [gu,ge,gc,gb,ga]; rfl) (by rw [gu,ge,gc,gb,ga]; rfl)
      exact valueText l hu (by rw [dword,gu,ge]; exact zero) (by rw [dword,gu,ge]; exact mask) ren

private def Selected (s : X86.State σ) (tool : Tool) (d : ObjData) (seen : Mask) (second : Bool) :=
  if (slotBit second &&& seen) ≠ 0 then ArgsRun s none
  else ValueRun s tool d (slotBit second ||| seen) second

private def KeyRun (s : X86.State σ) (tool : Tool) (d : ObjData) (seen : Mask) : Option Bool → Prop
  | none => ArgsRun s none
  | some second => Selected s tool d seen second

private theorem slotOne (l : ObjectLayout s tool) (h : ObjAt s t tool 10 d 0x76e)
    (r : KeyRegs t tool seen) (which : (!(dword t 14 == 0)) = false) :
    Selected s tool d seen false := by
  obtain ⟨a,pa,ga⟩ := x76e h.toSite.tracked
  obtain ⟨b,pb,gb,fb⟩ := x773 pa
  obtain ⟨u,pu,gu⟩ := x776 pb
  rw [fb,show dword a 3 = slotBit false by rw [dword,ga]; rfl,
    show dword a 15 = seen by rw [dword,ga]; exact r.mask] at pu
  have z : dword u 13 = 0 := by rw [dword,gu,gb,ga]; exact r.zero
  unfold Selected
  by_cases dup : (slotBit false &&& seen) ≠ 0
  · rw [beq_eq_false_iff_ne.mpr dup] at pu
    rw [ite_eq_left dup]
    have hu : ObjAt s u tool 10 d 0x778 := h.move pu (by rw [gu,gb,ga]; rfl) (by rw [gu,gb,ga]; rfl)
    exact fieldUnknown l hu z
  · have clear := Classical.not_not.mp dup
    rw [beq_iff_eq.mpr clear] at pu
    rw [ite_eq_right dup]
    have hu : ObjAt s u tool 10 d 0x746 := h.move pu (by rw [gu,gb,ga]; rfl) (by rw [gu,gb,ga]; rfl)
    exact routeValue l hu ⟨z,by rw [dword,gu,gb,ga]; exact r.tag,by rw [dword,gu,gb,ga]; exact r.mask⟩
      (by rw [dword,gu,gb,ga]; rfl) (by rw [dword,gu,gb,ga]; exact which)

private theorem slotTwo (l : ObjectLayout s tool) (h : ObjAt s t tool 10 d 0x73c)
    (r : KeyRegs t tool seen) (which : (!(dword t 14 == 0)) = true) :
    Selected s tool d seen true := by
  obtain ⟨a,pa,ga⟩ := x73c h.toSite.tracked
  obtain ⟨b,pb,gb,fb⟩ := x741 pa
  obtain ⟨u,pu,gu⟩ := x744 pb
  rw [fb,show dword a 3 = slotBit true by rw [dword,ga]; rfl,
    show dword a 15 = seen by rw [dword,ga]; exact r.mask] at pu
  have z : dword u 13 = 0 := by rw [dword,gu,gb,ga]; exact r.zero
  unfold Selected
  by_cases dup : (slotBit true &&& seen) ≠ 0
  · rw [beq_eq_false_iff_ne.mpr dup] at pu
    rw [ite_eq_left dup]
    have hu : ObjAt s u tool 10 d 0x778 := h.move pu (by rw [gu,gb,ga]; rfl) (by rw [gu,gb,ga]; rfl)
    exact fieldUnknown l hu z
  · have clear := Classical.not_not.mp dup
    rw [beq_iff_eq.mpr clear] at pu
    rw [ite_eq_right dup]
    have hu : ObjAt s u tool 10 d 0x746 := h.move pu (by rw [gu,gb,ga]; rfl) (by rw [gu,gb,ga]; rfl)
    exact routeValue l hu ⟨z,by rw [dword,gu,gb,ga]; exact r.tag,by rw [dword,gu,gb,ga]; exact r.mask⟩
      (by rw [dword,gu,gb,ga]; rfl) (by rw [dword,gu,gb,ga]; exact which)

private structure MissRegs (t : X86.State σ) (tool : Tool) (seen : Mask) : Prop
    extends KeyRegs t tool seen where
  tmp : gpr t 3 = tempPtr
  diff : (!(dword t 14 == 0)) = true

omit [Bindings] translation events [MemoryModel σ] [StackModel σ] [DataModel σ] in
private theorem MissRegs.same (r : MissRegs t tool seen) (eq : gpr u = gpr t) :
    MissRegs u tool seen :=
  ⟨⟨by rw [dword,eq]; exact r.zero,by rw [dword,eq]; exact r.tag,by rw [dword,eq]; exact r.mask⟩,
    by rw [eq,r.tmp],by rw [dword,eq]; exact r.diff⟩

private theorem checkContent (l : ObjectLayout s tool) (h : ObjAt s t tool 10 d 0x6f7)
    (r : MissRegs t tool seen) (eq : d.temp = key ++ [0]) (nz : 0 ∉ key) :
    ∃ u, ObjAt s u tool 10 d (if key = literal "content" then 0x73c else 0x70a) ∧
      MissRegs u tool seen := by
  obtain ⟨a,pa,ga⟩ := x6f7 h.toSite.tracked
  obtain ⟨b,pb,gb⟩ := x6fa pa
  have hb : ObjAt s b tool 10 d 0x701 := h.move pb (by rw [gb,ga]; rfl) (by rw [gb,ga]; rfl)
  obtain ⟨c,push⟩ := ToolsTrace.direct hb.toSite (hb.push l) 0xf90 0x706 0x88a rfl rfl rfl rfl (by decide)
  have src : gpr c 7 = tempPtr := by rw [push.keep 7 (by decide),gb,ga]; exact r.tmp
  have word : KeywordAt (gpr c 6) (literal "content") := by rw [push.keep 6 (by decide),gb]; exact .content
  obtain ⟨e,he,keep,val⟩ := readKey l hb push src eq nz word
  obtain ⟨f,pf,gf,ff⟩ := x706 he.toSite.tracked
  obtain ⟨u,pu,gu⟩ := x708 pf
  rw [ff,val] at pu
  simp only [decide_eq_true_eq] at pu
  refine ⟨u,he.move pu (by rw [gu,gf]) (by rw [gu,gf]),⟨⟨?_,?_,?_⟩,?_,?_⟩⟩
  · rw [dword,gu,gf,keep 13 (by decide),gb,ga]; exact r.zero
  · rw [dword,gu,gf,keep 12 (by decide),gb,ga]; exact r.tag
  · rw [dword,gu,gf,keep 15 (by decide),gb,ga]; exact r.mask
  · rw [gu,gf,keep 3 (by decide),gb,ga]; exact r.tmp
  · rw [dword,gu,gf,keep 14 (by decide),gb,ga]; exact r.diff

private theorem checkMode (l : ObjectLayout s tool) (h : ObjAt s t tool 10 d 0x710)
    (r : MissRegs t tool seen) (eq : d.temp = key ++ [0]) (nz : 0 ∉ key) :
    ∃ u, ObjAt s u tool 10 d (if key = literal "mode" then 0x73c else 0x723) ∧
      MissRegs u tool seen := by
  obtain ⟨a,pa,ga⟩ := x710 h.toSite.tracked
  obtain ⟨b,pb,gb⟩ := x713 pa
  have hb : ObjAt s b tool 10 d 0x71a := h.move pb (by rw [gb,ga]; rfl) (by rw [gb,ga]; rfl)
  obtain ⟨c,push⟩ := ToolsTrace.direct hb.toSite (hb.push l) 0xf90 0x71f 0x871 rfl rfl rfl rfl (by decide)
  have src : gpr c 7 = tempPtr := by rw [push.keep 7 (by decide),gb,ga]; exact r.tmp
  have word : KeywordAt (gpr c 6) (literal "mode") := by rw [push.keep 6 (by decide),gb]; exact .mode
  obtain ⟨e,he,keep,val⟩ := readKey l hb push src eq nz word
  obtain ⟨f,pf,gf,ff⟩ := x71f he.toSite.tracked
  obtain ⟨u,pu,gu⟩ := x721 pf
  rw [ff,val] at pu
  simp only [decide_eq_true_eq] at pu
  refine ⟨u,he.move pu (by rw [gu,gf]) (by rw [gu,gf]),⟨⟨?_,?_,?_⟩,?_,?_⟩⟩
  · rw [dword,gu,gf,keep 13 (by decide),gb,ga]; exact r.zero
  · rw [dword,gu,gf,keep 12 (by decide),gb,ga]; exact r.tag
  · rw [dword,gu,gf,keep 15 (by decide),gb,ga]; exact r.mask
  · rw [gu,gf,keep 3 (by decide),gb,ga]; exact r.tmp
  · rw [dword,gu,gf,keep 14 (by decide),gb,ga]; exact r.diff

private theorem checkToKey (l : ObjectLayout s tool) (h : ObjAt s t tool 10 d 0x729)
    (r : MissRegs t tool seen) (eq : d.temp = key ++ [0]) (nz : 0 ∉ key) :
    ∃ u, ObjAt s u tool 10 d (if key = literal "to" then 0x73c else 0x778) ∧
      MissRegs u tool seen := by
  obtain ⟨a,pa,ga⟩ := x729 h.toSite.tracked
  obtain ⟨b,pb,gb⟩ := x72c pa
  have hb : ObjAt s b tool 10 d 0x733 := h.move pb (by rw [gb,ga]; rfl) (by rw [gb,ga]; rfl)
  obtain ⟨c,push⟩ := ToolsTrace.direct hb.toSite (hb.push l) 0xf90 0x738 0x858 rfl rfl rfl rfl (by decide)
  have src : gpr c 7 = tempPtr := by rw [push.keep 7 (by decide),gb,ga]; exact r.tmp
  have word : KeywordAt (gpr c 6) (literal "to") := by rw [push.keep 6 (by decide),gb]; exact .toKey
  obtain ⟨e,he,keep,val⟩ := readKey l hb push src eq nz word
  obtain ⟨f,pf,gf,ff⟩ := x738 he.toSite.tracked
  obtain ⟨u,pu,gu⟩ := x73a pf
  rw [ff,val] at pu
  rw [show (if !decide (key = literal "to") then 0x778 else 0x73c) =
    (if key = literal "to" then 0x73c else 0x778) by by_cases ok : key = literal "to" <;> simp [ok]] at pu
  refine ⟨u,he.move pu (by rw [gu,gf]) (by rw [gu,gf]),⟨⟨?_,?_,?_⟩,?_,?_⟩⟩
  · rw [dword,gu,gf,keep 13 (by decide),gb,ga]; exact r.zero
  · rw [dword,gu,gf,keep 12 (by decide),gb,ga]; exact r.tag
  · rw [dword,gu,gf,keep 15 (by decide),gb,ga]; exact r.mask
  · rw [gu,gf,keep 3 (by decide),gb,ga]; exact r.tmp
  · rw [dword,gu,gf,keep 14 (by decide),gb,ga]; exact r.diff

private theorem tryTo (l : ObjectLayout s tool) (h : ObjAt s t tool 10 d 0x723)
    (r : MissRegs t tool seen) (eq : d.temp = key ++ [0]) (nz : 0 ∉ key) :
    KeyRun s tool d seen (if tool.tag = 5 ∧ key = literal "to" then some true else none) := by
  obtain ⟨a,pa,ga,fa⟩ := x723 h.toSite.tracked
  obtain ⟨b,pb,gb⟩ := x727 pa
  rw [fa,r.tag,(maskTests tool).2.2] at pb
  by_cases ren : tool.tag = 5
  · rw [decide_eq_true ren] at pb
    have hb : ObjAt s b tool 10 d 0x729 := h.move pb (by rw [gb,ga]) (by rw [gb,ga])
    obtain ⟨u,hu,ru⟩ := checkToKey l hb (r.same (gb.trans ga)) eq nz
    by_cases hit : key = literal "to"
    · rw [ite_eq_left hit] at hu
      rw [ite_eq_left ⟨ren,hit⟩]
      exact slotTwo l hu ru.toKeyRegs ru.diff
    · rw [ite_eq_right hit] at hu
      rw [ite_eq_right (fun q => hit q.2)]
      exact fieldUnknown l hu ru.zero
  · rw [decide_eq_false ren] at pb
    have hb : ObjAt s b tool 10 d 0x778 := h.move pb (by rw [gb,ga]) (by rw [gb,ga])
    rw [ite_eq_right (fun q => ren q.1)]
    exact fieldUnknown l hb (by rw [dword,gb,ga]; exact r.zero)

private theorem trySecondary (l : ObjectLayout s tool) (h : ObjAt s t tool 10 d 0x6eb)
    (r : MissRegs t tool seen) (eq : d.temp = key ++ [0]) (nz : 0 ∉ key) :
    KeyRun s tool d seen (if secondary tool = some key then some true else none) := by
  obtain ⟨a,pa,ga,fa⟩ := x6eb h.toSite.tracked
  obtain ⟨b,pb,gb⟩ := x6ef pa
  rw [fa,r.tag,(maskTests tool).2.1] at pb
  have rb := r.same (u := b) (gb.trans ga)
  by_cases four : tool.tag = 4
  · rw [decide_eq_true four] at pb
    have hb : ObjAt s b tool 10 d 0x710 := h.move pb (by rw [gb,ga]) (by rw [gb,ga])
    obtain ⟨u,hu,ru⟩ := checkMode l hb rb eq nz
    have mode : secondary tool = some (literal "mode") := by simp [secondary,four]
    rw [mode]
    by_cases hit : key = literal "mode"
    · rw [ite_eq_left hit] at hu
      rw [ite_eq_left (by rw [hit])]
      exact slotTwo l hu ru.toKeyRegs ru.diff
    · rw [ite_eq_right hit] at hu
      rw [ite_eq_right (fun q => hit (Option.some.inj q).symm)]
      have result := tryTo l hu ru eq nz
      rw [ite_eq_right (by rw [four]; simp)] at result
      exact result
  · rw [decide_eq_false four] at pb
    obtain ⟨c,pc,gc,fc⟩ := x6f1 pb
    obtain ⟨e,pe,ge⟩ := x6f5 pc
    rw [fc,rb.tag,(maskTests tool).1] at pe
    have re := r.same (u := e) (by rw [ge,gc,gb,ga])
    by_cases two : tool.tag = 2
    · rw [decide_eq_true two] at pe
      have he : ObjAt s e tool 10 d 0x6f7 := h.move pe (by rw [ge,gc,gb,ga]) (by rw [ge,gc,gb,ga])
      obtain ⟨f,hf,rf⟩ := checkContent l he re eq nz
      rw [secondary,ite_eq_left two]
      by_cases hit : key = literal "content"
      · rw [ite_eq_left hit] at hf
        rw [ite_eq_left (by rw [hit])]
        exact slotTwo l hf rf.toKeyRegs rf.diff
      · rw [ite_eq_right hit] at hf
        rw [ite_eq_right (fun q => hit (Option.some.inj q).symm)]
        obtain ⟨g,pg,gg,fg⟩ := x70a hf.toSite.tracked
        obtain ⟨u,pu,gu⟩ := x70e pg
        rw [fg,rf.tag,(maskTests tool).2.1,decide_eq_false four] at pu
        have hu : ObjAt s u tool 10 d 0x723 := hf.move pu (by rw [gu,gg]) (by rw [gu,gg])
        have result := tryTo l hu (rf.same (gu.trans gg)) eq nz
        rw [ite_eq_right (by rw [two]; simp)] at result
        exact result
    · rw [decide_eq_false two] at pe
      have he : ObjAt s e tool 10 d 0x723 := h.move pe (by rw [ge,gc,gb,ga]) (by rw [ge,gc,gb,ga])
      have result := tryTo l he re eq nz
      have test : secondary tool = some key ↔ tool.tag = 5 ∧ key = literal "to" := by
        by_cases ren : tool.tag = 5 <;> simp [secondary,two,four,ren,eq_comm]
      simp only [test]
      exact result

private theorem dispatch (l : ObjectLayout s tool) (h : ObjAt s t tool 10 d 0x6d4)
    (r : KeyRegs t tool seen) (tmp : gpr t 3 = tempPtr) (eq : d.temp = key ++ [0]) (nz : 0 ∉ key) :
    KeyRun s tool d seen (classifyKey tool key) := by
  obtain ⟨a,pa,ga⟩ := x6d4 h.toSite.tracked
  have ha : ObjAt s a tool 10 d 0x6d7 := h.move pa (by rw [ga]; rfl) (by rw [ga]; rfl)
  have addr : gpr a 5 + (-120#64) = slot s 120 := by rw [ha.bp]; rfl
  obtain ⟨b,pb,gb⟩ := x6d7 pa (by rw [addr]; exact (l.view ha.writes).key)
  have hb : ObjAt s b tool 10 d 0x6db := h.move pb (by rw [gb,ga]; rfl) (by rw [gb,ga]; rfl)
  obtain ⟨c,push⟩ := ToolsTrace.direct hb.toSite (hb.push l) 0xf90 0x6e0 0x8b0 rfl rfl rfl rfl (by decide)
  have src : gpr c 7 = tempPtr := by rw [push.keep 7 (by decide),gb,ga]; exact tmp
  have word : KeywordAt (gpr c 6) (primary tool) := by
    rw [push.keep 6 (by decide),gb,addr,(l.view ha.writes).keyVal rfl]; exact .first _
  obtain ⟨e,he,keep,val⟩ := readKey l hb push src eq nz word
  obtain ⟨f,pf,gf⟩ := x6e0 he.toSite.tracked
  obtain ⟨g,pg,gg,fg⟩ := x6e3 pf
  obtain ⟨u,pu,gu⟩ := x6e5 pg
  rw [fg,show dword f 0 = dword e 0 by rw [dword,gf]; rfl,val] at pu
  have ru : KeyRegs u tool seen := by
    constructor
    · rw [dword,gu,gg,gf]; change (gpr e 13).setWidth 32 = _
      rw [keep 13 (by decide),gb,ga]; exact r.zero
    · rw [dword,gu,gg,gf]; change (gpr e 12).setWidth 32 = _
      rw [keep 12 (by decide),gb,ga]; exact r.tag
    · rw [dword,gu,gg,gf]; change (gpr e 15).setWidth 32 = _
      rw [keep 15 (by decide),gb,ga]; exact r.mask
  have cmp : (dword u 14 == 0) = decide (key = primary tool) := by
    rw [show dword u 14 = dword e 0 by rw [dword,gu,gg,gf]; exact narrow32 _,val]
  unfold classifyKey
  by_cases hit : key = primary tool
  · rw [decide_eq_true hit] at pu cmp
    rw [ite_eq_left hit]
    have hu : ObjAt s u tool 10 d 0x76e := he.move pu (by rw [gu,gg,gf]; rfl) (by rw [gu,gg,gf]; rfl)
    exact slotOne l hu ru (by rw [cmp]; rfl)
  · rw [decide_eq_false hit] at pu cmp
    rw [ite_eq_right hit]
    have hu : ObjAt s u tool 10 d 0x6eb := he.move pu (by rw [gu,gg,gf]; rfl) (by rw [gu,gg,gf]; rfl)
    have temp : gpr u 3 = tempPtr := by
      rw [gu,gg,gf]; change gpr e 3 = _
      rw [keep 3 (by decide),gb,ga]; exact tmp
    exact trySecondary l hu ⟨ru,temp,by rw [cmp]; rfl⟩ eq nz

private def FieldProgress (s : X86.State σ) (tool : Tool) (seen : Mask) (o : Buffers) :
    Option ((Bytes × Bytes) × Bytes) → Prop
  | none => ArgsRun s none
  | some (a,tail) => FieldExit s tool tail (markField tool seen o a)

omit [StackModel σ] in
private theorem mergeField (run : KeyRun s tool d seen (classifyKey tool key)) :
    FieldProgress s tool seen d.out (do
      let (v,tail) ← (string d.rest).result
      return ((key,v),tail)) := by
  cases label : classifyKey tool key with
  | none =>
    rw [label] at run
    cases (string d.rest).result with
    | none => exact run
    | some p =>
      obtain ⟨v,tail⟩ := p
      change FieldExit s tool tail (markField tool seen d.out (key,v))
      simp only [markField,label,bind,Option.bind_none]
      exact run
  | some sec =>
    rw [label] at run
    change Selected s tool d seen sec at run
    unfold Selected at run
    split at run
    · rename_i dup
      cases (string d.rest).result with
      | none => exact run
      | some p =>
        obtain ⟨v,tail⟩ := p
        change FieldExit s tool tail (markField tool seen d.out (key,v))
        simp only [markField,label,bind,Option.bind_some,ite_eq_left dup]
        exact run
    · rename_i fresh
      unfold ValueRun at run
      cases eq : (string d.rest).result with
      | none => rw [eq] at run; exact run
      | some p =>
        obtain ⟨v,tail⟩ := p
        rw [eq] at run
        change FieldExit s tool tail (markField tool seen d.out (key,v))
        simp only [markField,label,bind,Option.bind_some,ite_eq_right fresh]
        change FieldExit s tool tail ((storeValue tool d.out sec v).map (fun o => (slotBit sec ||| seen,o))) at run
        cases e : storeValue tool d.out sec v <;> rw [e] at run <;> exact run

private def afterName (s : X86.State σ) (tool : Tool) (seen : Mask) (d : ObjData) (key : Bytes) :=
  FieldProgress s tool seen d.out (do
    let (k,58 :: rest) ← some (key,d.rest) | none
    let (v,tail) ← (string rest).result
    return ((k,v),tail))

private theorem colonStep (l : ObjectLayout s tool) (h : ObjAt s t tool 10 d 0x6b6)
    (r : KeyRegs t tool seen) (tmp : gpr t 3 = tempPtr) (eq : d.temp = key ++ [0]) (nz : 0 ∉ key) :
    afterName s tool seen d key := by
  have adr : gpr t 5 + (-56#64) = slot s 56 := by rw [h.bp]; rfl
  obtain ⟨a,pa,ga⟩ := x6b6 h.toSite.tracked (by rw [adr]; exact (l.view h.writes).cursor)
  have ha : ObjAt s a tool 10 d 0x6ba := h.move pa (by rw [ga]; rfl) (by rw [ga]; rfl)
  have lim : gpr a 5 + (-48#64) = slot s 48 := by rw [ha.bp]; rfl
  obtain ⟨b,pb,gb,fb⟩ := x6ba pa (by rw [lim]; exact (l.view ha.writes).limit)
  obtain ⟨c,pc,gc⟩ := x6be pb
  have pos : gpr a 0 = objCur s d.rest := by rw [ga,adr,(l.view h.writes).pos (by decide)]; rfl
  rw [fb,lim,(l.view ha.writes).endVal (by decide),pos,(curEnd _ _ (l.view h.writes).room).1] at pc
  unfold afterName
  cases rest : d.rest with
  | nil =>
    rw [rest] at pc
    have hc : ObjAt s c tool 10 d 0xa0c := h.move pc (by rw [gc,gb,ga]; rfl) (by rw [gc,gb,ga]; rfl)
    exact hc.fail l (by rw [dword,gc,gb,ga]; exact r.zero)
  | cons x xs =>
    rw [rest] at pc
    have hc : ObjAt s c tool 10 d 0x6c4 := h.move pc (by rw [gc,gb,ga]; rfl) (by rw [gc,gb,ga]; rfl)
    obtain ⟨rd,val⟩ := hc.head l rest (r := 0) (by rw [gc,gb,pos])
    obtain ⟨e,pe,ge,fe⟩ := x6c4 hc.toSite.tracked rd
    obtain ⟨f,pf,gf⟩ := x6c7 pe
    rw [fe,val,show (x.toBitVec == 58) = decide (x = 58) from octetEq x 58] at pf
    by_cases hit : x = 58
    · rw [decide_eq_true hit] at pf
      subst x
      obtain ⟨g,pg,gg⟩ := x6cd pf
      have hg : ObjAt s g tool 10 d 0x6d0 := hc.move pg (by rw [gg,gf,ge]; rfl) (by rw [gg,gf,ge]; rfl)
      have dst : gpr g 5 + (-56#64) = slot s 56 := by rw [hg.bp]; rfl
      obtain ⟨u,w⟩ := x6d0 hg.toSite (by rw [dst]; exact (l.view hg.writes).write _ (by decide))
      have next : gpr g 0 = objCur s xs := by rw [gg,gf,ge,gc,gb,pos,rest]; exact curStep s 58 xs
      have hu := hg.consume l w dst (pre := [58]) rest next
      have ru : KeyRegs u tool seen := by
        constructor
        · rw [dword,w.regs,gg,gf,ge,gc,gb,ga]; exact r.zero
        · rw [dword,w.regs,gg,gf,ge,gc,gb,ga]; exact r.tag
        · rw [dword,w.regs,gg,gf,ge,gc,gb,ga]; exact r.mask
      exact mergeField (dispatch l hu ru (by rw [w.regs,gg,gf,ge,gc,gb,ga]; exact tmp) eq nz)
    · rw [decide_eq_false hit] at pf
      have hf : ObjAt s f tool 10 d 0xa0c := hc.move pf (by rw [gf,ge]) (by rw [gf,ge])
      have fail := hf.fail l (by rw [dword,gf,ge,gc,gb,ga]; exact r.zero)
      simp only [bind,Option.bind_some]
      split
      · rename_i k tail e
        cases e; contradiction
      · exact fail

private theorem readName (l : ObjectLayout s tool) (h : ObjAt s t tool 10 d 0x69f)
    (r : LoopRegs t tool seen) : FieldProgress s tool seen d.out (readField d.rest) := by
  obtain ⟨a,pa,ga⟩ := x69f h.toSite.tracked
  obtain ⟨b,pb,gb⟩ := x6a3 pa
  have hb : ObjAt s b tool 10 d 0x6a6 := h.move pb (by rw [gb,ga]; rfl) (by rw [gb,ga]; rfl)
  obtain ⟨c,push⟩ := ToolsTrace.direct hb.toSite (hb.push l) 0xa30 0x6ab 0x385 rfl rfl rfl rfl (by decide)
  have src : gpr c 7 = slot s 56 := by rw [push.keep 7 (by decide),gb,ga,h.bp]; rfl
  have dst : gpr c 6 = stringAddr s false := by rw [push.keep 6 (by decide),gb,ga]; exact r.temp
  obtain ⟨e,he,keep,val⟩ := readString l hb push src dst
  obtain ⟨f,pf,gf⟩ := x6ab he.toSite.tracked
  obtain ⟨g,pg,gg,fg⟩ := x6ae pf
  obtain ⟨u,pu,gu⟩ := x6b0 pg
  rw [fg,show dword f 0 = dword e 0 by rw [dword,gf]; rfl,val] at pu
  have z : dword u 13 = 0 := by rw [dword,gu,gg,gf,BitVec.xor_self]; rfl
  rw [readField,StringRun.result]
  cases good : (string d.rest).success
  · rw [good] at pu
    have hu : ObjAt s u tool 10 (afterString d false) 0xa0c := by
      apply he.move pu
      all_goals rw [gu,gg,gf]; rfl
    exact hu.fail l z
  · rw [good] at pu
    have hu : ObjAt s u tool 10 (afterString d false) 0x6b6 := by
      apply he.move pu
      all_goals rw [gu,gg,gf]; rfl
    have result : (string d.rest).result = some ((string d.rest).payload,(string d.rest).rest) := by
      rw [StringRun.result,good]; rfl
    obtain ⟨stores,nz,_⟩ := string_success result
    have ru : KeyRegs u tool seen := by
      refine ⟨z,?_,?_⟩
      · rw [dword,gu,gg,gf]; change (gpr e 12).setWidth 32 = _
        rw [keep 12 (by decide),gb,ga]; exact r.tag
      · rw [dword,gu,gg,gf]; change (gpr e 15).setWidth 32 = _
        rw [keep 15 (by decide),gb,ga]; exact r.seenVal
    have tmp : gpr u 3 = tempPtr := by
      rw [gu,gg,gf]; change gpr e 3 = _
      rw [keep 3 (by decide),gb,ga]; exact r.temp
    exact colonStep l hu ru tmp stores nz

omit [Bindings] translation events [MemoryModel σ] [StackModel σ] [DataModel σ] in
private theorem LoopRegs.same (r : LoopRegs t tool seen) (eq : gpr u = gpr t) :
    LoopRegs u tool seen :=
  ⟨by rw [dword,eq]; exact r.want,by rw [dword,eq]; exact r.tag,by rw [eq,r.temp],
    by rw [dword,eq]; exact r.seenVal⟩

private def endTest (s : X86.State σ) (tool : Tool) (d : ObjData) (seen : Mask) (pc : Nat) :=
  ∃ u, ObjAt s u tool 10 d pc ∧ LoopRegs u tool seen

omit [StackModel σ] in
private theorem loopTest (h : ObjAt s t tool 10 d 0x670) (r : LoopRegs t tool seen) :
    endTest s tool d seen (if seen = wanted tool then 0x9a8 else if seen = 0 then 0x69f else 0x67e) := by
  obtain ⟨a,pa,ga,fa⟩ := x670 h.toSite.tracked
  obtain ⟨b,pb,gb⟩ := x673 pa
  rw [fa,r.seenVal,r.want] at pb
  by_cases done : seen = wanted tool
  · rw [beq_iff_eq.mpr done] at pb
    rw [ite_eq_left done]
    exact ⟨b,h.move pb (by rw [gb,ga]) (by rw [gb,ga]),r.same (gb.trans ga)⟩
  · rw [beq_eq_false_iff_ne.mpr done] at pb
    rw [ite_eq_right done]
    obtain ⟨c,pc,gc,fc⟩ := x679 pb
    obtain ⟨u,pu,gu⟩ := x67c pc
    rw [fc,show dword b 15 = seen by rw [dword,gb,ga]; exact r.seenVal] at pu
    simp only [beq_iff_eq] at pu
    exact ⟨u,h.move pu (by rw [gu,gc,gb,ga]) (by rw [gu,gc,gb,ga]),r.same (by rw [gu,gc,gb,ga])⟩

private def nextField : Bytes → Option ((Bytes × Bytes) × Bytes)
  | 44 :: xs => readField xs
  | _ => none

omit [Bindings] in
private theorem nextField_cons (x : UInt8) (xs : Bytes) :
    nextField (x::xs) = if x = 44 then readField xs else none := by
  unfold nextField
  split
  · rename_i rest eq
    cases eq; rfl
  · rename_i no
    rw [ite_eq_right (fun hit => no xs (by rw [hit]))]

private theorem commaStep (l : ObjectLayout s tool) (h : ObjAt s t tool 10 d 0x67e)
    (r : LoopRegs t tool seen) : FieldProgress s tool seen d.out (nextField d.rest) := by
  have adr : gpr t 5 + (-56#64) = slot s 56 := by rw [h.bp]; rfl
  obtain ⟨a,pa,ga⟩ := x67e h.toSite.tracked (by rw [adr]; exact (l.view h.writes).cursor)
  obtain ⟨b,pb,gb⟩ := x682 pa
  have hb : ObjAt s b tool 10 d 0x685 := h.move pb (by rw [gb,ga]; rfl) (by rw [gb,ga]; rfl)
  have lim : gpr b 5 + (-48#64) = slot s 48 := by rw [hb.bp]; rfl
  obtain ⟨c,pc,gc,fc⟩ := x685 pb (by rw [lim]; exact (l.view hb.writes).limit)
  obtain ⟨e,pe,ge⟩ := x689 pc
  have pos : gpr b 0 = objCur s d.rest := by rw [gb,ga,adr,(l.view h.writes).pos (by decide)]; rfl
  have z : dword b 13 = 0 := by rw [dword,gb,BitVec.xor_self]; rfl
  rw [fc,lim,(l.view hb.writes).endVal (by decide),pos,(curEnd _ _ (l.view h.writes).room).1] at pe
  cases rest : d.rest with
  | nil =>
    rw [rest] at pe
    have he : ObjAt s e tool 10 d 0xa0c := h.move pe (by rw [ge,gc,gb,ga]; rfl) (by rw [ge,gc,gb,ga]; rfl)
    exact he.fail l (by rw [dword,ge,gc]; exact z)
  | cons x xs =>
    rw [rest] at pe
    have he : ObjAt s e tool 10 d 0x68f := h.move pe (by rw [ge,gc,gb,ga]; rfl) (by rw [ge,gc,gb,ga]; rfl)
    obtain ⟨rd,val⟩ := he.head l rest (r := 0) (by rw [ge,gc,pos])
    obtain ⟨f,pf,gf,ff⟩ := x68f he.toSite.tracked rd
    obtain ⟨g,pg,gg⟩ := x692 pf
    rw [ff,val,show (x.toBitVec == 44) = decide (x = 44) from octetEq x 44] at pg
    rw [nextField_cons]
    by_cases hit : x = 44
    · rw [decide_eq_true hit] at pg
      rw [ite_eq_left hit]
      obtain ⟨m,pm,gm⟩ := x698 pg
      have hm : ObjAt s m tool 10 d 0x69b := he.move pm (by rw [gm,gg,gf]; rfl) (by rw [gm,gg,gf]; rfl)
      have dst : gpr m 5 + (-56#64) = slot s 56 := by rw [hm.bp]; rfl
      obtain ⟨u,w⟩ := x69b hm.toSite (by rw [dst]; exact (l.view hm.writes).write _ (by decide))
      have next : gpr m 0 = objCur s xs := by rw [gm,gg,gf,ge,gc,pos,rest]; exact curStep s x xs
      have hu := hm.consume l w dst (pre := [x]) rest next
      have ru : LoopRegs u tool seen := by
        constructor
        · rw [dword,w.regs,gm,gg,gf,ge,gc,gb,ga]; exact r.want
        · rw [dword,w.regs,gm,gg,gf,ge,gc,gb,ga]; exact r.tag
        · rw [w.regs,gm,gg,gf,ge,gc,gb,ga]; exact r.temp
        · rw [dword,w.regs,gm,gg,gf,ge,gc,gb,ga]; exact r.seenVal
      exact readName l hu ru
    · rw [decide_eq_false hit] at pg
      rw [ite_eq_right hit]
      have hg : ObjAt s g tool 10 d 0xa0c := he.move pg (by rw [gg,gf]) (by rw [gg,gf])
      exact hg.fail l (by rw [dword,gg,gf,ge,gc]; exact z)

variable {a b : Bytes × Bytes} {next : Mask} {outBuf : Buffers}

omit [Bindings] in
private theorem maskChange (ok : markField tool seen o a = some (next,outBuf)) :
    ∃ sec : Bool, (sec = true → wanted tool = 3) ∧
      slotBit sec &&& seen = 0 ∧ next = slotBit sec ||| seen := by
  unfold markField at ok
  obtain ⟨sec,cls,step⟩ := Option.bind_eq_some_iff.mp ok
  split at step
  · contradiction
  · rename_i free
    obtain ⟨val,_,done⟩ := Option.bind_eq_some_iff.mp step
    cases done
    refine ⟨sec,?_,Classical.not_not.mp free,rfl⟩
    intro eq
    subst sec
    rcases keySchema tool with ⟨no,_⟩ | ⟨_,_,_,want,_⟩
    · simp [classifyKey,no] at cls
    · exact want

omit [Bindings] in
private theorem twiceComplete (one : markField tool 0 blank a = some (seen,o))
    (two : markField tool seen o b = some (next,outBuf)) :
    seen ≠ wanted tool ∧ next = wanted tool := by
  obtain ⟨i,hi,_,rfl⟩ := maskChange one
  obtain ⟨j,hj,free,rfl⟩ := maskChange two
  cases i <;> cases j
  · exact False.elim ((by decide : (slotBit false &&& (slotBit false ||| 0) : Mask) ≠ 0) free)
  · rw [hj rfl]; decide
  · rw [hi rfl]; decide
  · exact False.elim ((by decide : (slotBit true &&& (slotBit true ||| 0) : Mask) ≠ 0) free)

omit [Bindings] in
private theorem afterFirst_eq (a : Bytes × Bytes) (xs : Bytes) :
    afterFirst a xs = if closeObject xs then some [a] else (do
      let (b,last) ← nextField xs
      if closeObject last then some [a,b] else none) := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    rw [nextField_cons,closeEq]
    by_cases close : x = 125
    · subst x
      rw [ite_eq_right (by decide : (125 : UInt8) ≠ 44)]
      cases h : (space xs).isEmpty <;> simp [afterFirst,h]
    by_cases comma : x = 44
    · subst x
      rw [ite_eq_left rfl,ite_eq_right close]
      simp only [afterFirst,Bool.false_eq_true,ite_false]
      cases readField xs with
      | none => rfl
      | some p =>
        obtain ⟨b,last⟩ := p
        simp only [bind,Option.bind_some]
        split
        · rename_i bb rest eq
          cases eq; rfl
        · rename_i ne
          unfold closeObject
          split
          · rename_i rest
            exact False.elim (ne b rest rfl)
          · rfl
    · rw [ite_eq_right close,ite_eq_right comma]
      unfold afterFirst
      split
      · rename_i rest eq; cases eq; contradiction
      · rename_i rest eq; cases eq; contradiction
      · rfl

omit [Bindings] in
private theorem marked_first (one : markField tool 0 blank a = some (seen,o)) :
    marked tool [a] = if seen = wanted tool then some o else none := by
  simp only [marked,List.foldlM_cons,List.foldlM_nil,one,bind,Option.bind_some,pure]

omit [Bindings] in
private theorem marked_both (one : markField tool 0 blank a = some (seen,o)) (b : Bytes × Bytes) :
    marked tool [a,b] = (markField tool seen o b).map Prod.snd := by
  simp only [marked,List.foldlM_cons,List.foldlM_nil,one,bind,Option.bind_some,pure]
  cases eq : markField tool seen o b with
  | none => rfl
  | some p =>
    obtain ⟨n,v⟩ := p
    have done := (twiceComplete one eq).2
    simp [done]

omit [Bindings] in
private theorem first_failed (bad : markField tool 0 blank a = none) (xs : Bytes) :
    (afterFirst a xs).bind (marked tool) = none := by
  rw [afterFirst_eq]
  split
  · simp only [marked,List.foldlM_cons,bad,bind,Option.bind_some,Option.bind_none]
  · cases nextField xs with
    | none => rfl
    | some p =>
      obtain ⟨b,last⟩ := p
      simp only [bind,Option.bind_some]
      cases closeObject last <;> simp only [marked,List.foldlM_cons,bad,bind,Option.bind_some,Option.bind_none,ite_true,ite_false,Bool.false_eq_true]

omit [Bindings] in
private theorem first_done (one : markField tool 0 blank a = some (seen,o))
    (done : seen = wanted tool) (xs : Bytes) :
    (afterFirst a xs).bind (marked tool) = verdictFor o (closeObject xs) := by
  rw [afterFirst_eq,verdictFor]
  split
  · rw [Option.bind_some,marked_first one,ite_eq_left done]
  · cases nextField xs with
    | none => rfl
    | some p =>
      obtain ⟨b,last⟩ := p
      have bad : markField tool seen o b = none := by
        cases eq : markField tool seen o b with
        | none => rfl
        | some p =>
          obtain ⟨n,v⟩ := p
          exact False.elim ((twiceComplete one eq).1 done)
      simp only [bind,Option.bind_some]
      cases cls : closeObject last
      · rfl
      · change marked tool [a,b] = none
        rw [marked_both one,bad]; rfl

omit [Bindings] in
private theorem afterFirst_more (one : markField tool 0 blank a = some (seen,o))
    (more : seen ≠ wanted tool) (xs : Bytes) :
    (afterFirst a xs).bind (marked tool) =
      ((nextField xs).bind fun p => (markField tool seen o p.1).bind fun q =>
        verdictFor q.2 (closeObject p.2)) := by
  rw [afterFirst_eq]
  split
  · rename_i yes
    have no : nextField xs = none := by
      unfold closeObject at yes
      split at yes
      · rfl
      · contradiction
    rw [Option.bind_some,marked_first one,ite_eq_right more,no]; rfl
  · cases nextField xs with
    | none => rfl
    | some p =>
      obtain ⟨b,last⟩ := p
      simp only [bind,Option.bind_some]
      cases closeObject last
      · cases markField tool seen o b <;> rfl
      · change marked tool [a,b] = _
        rw [marked_both one]
        cases markField tool seen o b <;> rfl

private theorem completeFields (l : ObjectLayout s tool) (h : ObjAt s t tool 10 d 0x670)
    (r : LoopRegs t tool seen) (eq : seen = wanted tool) :
    ArgsRun s (verdictFor d.out (closeObject d.rest)) := by
  have test := loopTest h r
  rw [ite_eq_left eq] at test
  obtain ⟨u,hu,_⟩ := test
  exact closeSteps l hu

private theorem moreFields (l : ObjectLayout s tool) (one : markField tool 0 blank a = some (seen,o))
    (h : ObjAt s t tool 10 ⟨xs,v,o⟩ 0x670) (r : LoopRegs t tool seen) (more : seen ≠ wanted tool) :
    ArgsRun s ((afterFirst a xs).bind (marked tool)) := by
  have nz : seen ≠ 0 := by
    obtain ⟨b,_,_,rfl⟩ := maskChange one
    cases b <;> decide
  have test := loopTest h r
  rw [ite_eq_right more,ite_eq_right nz] at test
  obtain ⟨u,hu,ru⟩ := test
  have parse : FieldProgress s tool seen o (nextField xs) := commaStep l hu ru
  rw [afterFirst_more one more]
  cases eq : nextField xs with
  | none => rw [eq] at parse; exact parse
  | some p =>
    obtain ⟨b,last⟩ := p
    rw [eq] at parse
    change FieldExit s tool last (markField tool seen o b) at parse
    rw [Option.bind_some]
    cases two : markField tool seen o b with
    | none => rw [two] at parse; exact parse
    | some q =>
      obtain ⟨mask,out⟩ := q
      rw [two] at parse
      obtain ⟨z,tmp,hz,rz⟩ := parse
      exact completeFields l hz rz (twiceComplete one two).2

private theorem fieldSteps (l : ObjectLayout s tool) : FieldsRun s tool := by
  intro u xs h r
  have test := loopTest h r
  have neq : (0 : Mask) ≠ wanted tool := by cases tool <;> decide
  rw [ite_eq_right neq,ite_eq_left rfl] at test
  obtain ⟨t,ht,rt⟩ := test
  have parse : FieldProgress s tool 0 blank (readField xs) := readName l ht rt
  rw [fieldList]
  cases eq : readField xs with
  | none => rw [eq] at parse; exact parse
  | some p =>
    obtain ⟨a,tail⟩ := p
    rw [eq] at parse
    change FieldExit s tool tail (markField tool 0 blank a) at parse
    change ArgsRun s ((afterFirst a tail).bind (marked tool))
    cases one : markField tool 0 blank a with
    | none =>
      rw [one] at parse
      rw [first_failed one]; exact parse
    | some q =>
      obtain ⟨mask,out⟩ := q
      rw [one] at parse
      obtain ⟨z,tmp,hz,rz⟩ := parse
      by_cases done : mask = wanted tool
      · rw [first_done one done]
        exact completeFields l hz rz done
      · exact moreFields l one hz rz done

structure ArgsLayout (s : X86.State σ) (f : Frame) : Prop extends TextLayout s f.body where
  object : ∀ tool, Tool.fromTag f.tag = some tool → f.body ≠ [] → f.body.length ≤ argsMax →
    text f.body = true → ObjectLayout s tool

omit [StackModel σ] in
private theorem rejectedRun (ret : TracedReturned toolArgsCode s t after 0)
    (stores : ParserWrites s after) : ArgsRun s none :=
  ⟨t,⟨⟨ret.path.forget.path,fun zero => .ofFlow (ret.path.resume zero)⟩,ret.rip,ret.ready,ret.sp,rfl,ret.saved,ret.value⟩,
    by rw [ret.mem]; exact stores,by intro _ eq; contradiction⟩

omit [Bindings] in
private theorem validTag : ∀ tag : UInt8, tag < 7 → (Tool.fromTag tag).isSome = true := by decide

theorem toolArgs_ret (f : Frame) (l : ArgsLayout s f)
    (h : Binary.Site toolArgsCode s 0x440)
    (tag : (dword s 7).toNat = f.tag.toNat) (len : (dword s 2).toNat = f.body.length) :
    ArgsRun s (toolArgsBuffers f) := by
  by_cases bad : f.tag ≥ 7 ∨ f.body = [] ∨ argsMax < f.body.length ∨ text f.body = false
  · obtain ⟨none,t,_,_,ret⟩ := toolArgs_early_reject_traced f l.toTextLayout h tag len bad
    rw [toolArgsBuffers_eq,none]
    rcases ret with a | b
    · exact rejectedRun a (.inl rfl)
    · exact rejectedRun b (.inr (.inl rfl))
  simp only [not_or] at bad
  obtain ⟨lt,ne,short,ok⟩ := bad
  have valid : text f.body = true := by
    cases e : text f.body with
    | false => exact (ok e).elim
    | true => rfl
  have small : f.tag < 7 := Nat.lt_of_not_ge (show ¬7 ≤ f.tag.toNat from lt)
  have size : f.body.length ≤ argsMax := Nat.le_of_not_lt short
  obtain ⟨tool,decode⟩ := Option.isSome_iff_exists.mp (validTag f.tag small)
  have layout := l.object tool decode ne size valid
  have low : (dword s 7).toNat ≤ 6 := by
    rw [tag]; have a : f.tag.toNat < 7 := small; omega
  obtain ⟨a,_,_,start⟩ := toolArgs_text_steps_traced l.toTextLayout h low len ⟨List.length_pos_iff.mpr ne,size⟩
  rw [valid] at start
  rw [toolArgsBuffers_eq,← marked_matches_prepare f decode ne size valid,openObject]
  have init : ∃ u, ObjAt s u tool 5 (initialData (space f.body)) 0x613 ∧ InitRegs s u tool := by
    have txt := l.toTextLayout
    cases eq : f.body with
    | nil => contradiction
    | cons x xs =>
      rw [eq] at txt len
      exact leadingSteps layout txt start len
  obtain ⟨u,hu,ru⟩ := init
  exact openBrace layout hu ru (fieldSteps layout)

omit [MemoryModel σ] [DataModel σ] [StackModel σ] in
private theorem sameSteps {n : Nat} (p : Steps s t n) (q : Steps s u n) : t = u := by
  induction p generalizing u with
  | nil => cases q; rfl
  | cons step _ ih =>
    cases q with
    | cons step' rest =>
      cases CoreTransfer.deterministic step step'
      exact ih rest

theorem toolArgs_matches_prepare (f : Frame) (l : ArgsLayout s f)
    (h : Binary.Site toolArgsCode s 0x440)
    (tag : (dword s 7).toNat = f.tag.toNat) (len : (dword s 2).toNat = f.body.length) :
    ∃ n, (∃ t, Steps s t n) ∧ ∀ t, Steps s t n →
      ObjectRet s t t.external (if (prepare f).isSome then 1 else 0) ∧
      (gpr t 0 = 1 ↔ ∃ a, ValidAction f a) ∧
      (∀ a, ValidAction f a → prepare f = some a ∧ OutputAt s t (outputs a)) := by
  have run := toolArgs_ret f l h tag len
  rw [toolArgsBuffers_eq] at run
  obtain ⟨u,ret,_,out⟩ := run
  obtain ⟨n,p⟩ := ret.path
  refine ⟨n,⟨u,p⟩,?_⟩
  intro t q
  have same := sameSteps q p
  subst t
  have valid : ∀ a, ValidAction f a ↔ prepare f = some a := by
    intro a
    rw [← toolArgs_iff_valid,toolArgs_model_matches_prepare]
  rw [Option.isSome_map] at ret
  refine ⟨⟨ret.path,ret.rip,ret.ready,ret.sp,ret.mem,ret.saved,ret.value⟩,?_,?_⟩
  · simp only [valid,ret.value]
    cases prepare f <;> simp
  · intro a good
    have answer := (valid a).mp good
    exact ⟨answer,out _ (by rw [answer]; rfl)⟩

theorem toolArgs_work_confined (f : Frame) (l : ArgsLayout s f)
    (h : Binary.Site toolArgsCode s 0x440)
    (tag : (dword s 7).toNat = f.tag.toNat) (len : (dword s 2).toNat = f.body.length) :
    ∃ n, (∃ t, Steps s t n) ∧ ∀ t, Steps s t n → gpr t 0 = 1 →
      ∃ a, ValidAction f a ∧ OutputAt s t (outputs a) ∧
        Canonical (f.tag == 0) (outputs a).first ∧
        (f.tag = 5 → Canonical false (outputs a).second) ∧
        (f.tag ≠ 5 → (outputs a).second = [0]) ∧
        (outputs a).value = a.value ++ [0] ∧ 0 ∉ a.value ∧ text a.value = true ∧
        (outputs a).value.length ≤ argsMax + 1 := by
  obtain ⟨n,existsRun,post⟩ := toolArgs_matches_prepare f l h tag len
  refine ⟨n,existsRun,?_⟩
  intro u steps success
  obtain ⟨_,iff,write⟩ := post u steps
  obtain ⟨a,valid⟩ := iff.mp success
  have ok := toolArgs_iff_valid.mpr valid
  obtain ⟨first,second,other⟩ := toolArgs_model_work_confined ok
  exact ⟨a,valid,(write a valid).2,first,second,other,toolArgs_value_safe ok⟩

theorem toolArgs_mapped (f : Frame) (l : ArgsLayout s f)
    (mapped : JobChannel.Startup.Mapped ToolsElf.image s)
    (ready : ReadyToStep s) (rip : s.RIP = pcAt 0x440)
    (wide : 0x100100000 ≤ memoryLimit σ)
    (tag : (dword s 7).toNat = f.tag.toNat) (len : (dword s 2).toNat = f.body.length) :
    ∃ n, (∃ t, Steps s t n) ∧ ∀ t, Steps s t n →
      ObjectRet s t t.external (if (prepare f).isSome then 1 else 0) ∧
      (gpr t 0 = 1 ↔ ∃ a, ValidAction f a) ∧
      (∀ a, ValidAction f a → prepare f = some a ∧ OutputAt s t (outputs a)) :=
  toolArgs_matches_prepare f l (ToolsElf.site toolArgsFound mapped ready rip wide) tag len

end Frames

open Kernel.Spec.Elf in
theorem KeywordAt.pinned {addr : BitVec 64} {key : Bytes} (hit : KeywordAt addr key) :
    let ph := parsePhdr ToolsElf.image 1
    let offset := addr.toNat - ph.pVaddr
    let data := key ++ [0]
    1 < elfPhCount ToolsElf.image ∧ ph.pType = 1 ∧ ph.pFlags = 4 ∧
      ph.pVaddr + offset = addr.toNat ∧ offset + data.length ≤ ph.pFilesz ∧
      ∀ i : Fin data.length, baByte ToolsElf.image (ph.pOffset + offset + i.val) = data[i.val] := by
  apply readOnlyData (addr := addr.toNat) (data := key ++ [0])
  cases hit
  case first tool => cases tool <;> decide +kernel
  all_goals decide +kernel

end JobChannel.HTTPS.Agent.ToolsArgs
