import Harness.Spec.Channel.Harness.Frames

set_option autoImplicit false
namespace JobChannel.Harness

inductive Tool where
  | listDir | readFile | writeFile | stat | chmod | rename | run
  deriving DecidableEq, Repr

def Tool.tag : Tool → UInt8
  | .listDir => 0
  | .readFile => 1
  | .writeFile => 2
  | .stat => 3
  | .chmod => 4
  | .rename => 5
  | .run => 6

def Tool.name : Tool → String
  | .listDir => "list_dir"
  | .readFile => "read_file"
  | .writeFile => "write_file"
  | .stat => "stat"
  | .chmod => "chmod"
  | .rename => "rename"
  | .run => "run"

def Tool.fromTag : UInt8 → Option Tool
  | 0 => some .listDir
  | 1 => some .readFile
  | 2 => some .writeFile
  | 3 => some .stat
  | 4 => some .chmod
  | 5 => some .rename
  | 6 => some .run
  | _ => none

theorem Tool.decode_tag (t : Tool) : fromTag t.tag = some t := by cases t <;> rfl

theorem Tool.tag_lt (t : Tool) : t.tag < 7 := by cases t <;> decide

structure Call where
  tool : Tool
  id : Bytes
  args : Bytes
  deriving DecidableEq, Repr

inductive Item where
  | call (c : Call)
  | message (body : Bytes)
  deriving DecidableEq, Repr

def Call.frame (c : Call) : Frame := ⟨c.tool.tag, c.args⟩

def Item.asCall : Item → Option Call
  | .call c => some c
  | .message _ => none

def commands (items : List Item) : List Call := items.filterMap Item.asCall

def ids (items : List Item) := (commands items).map Call.id

def text (b : Bytes) := !(b.contains 0) && (String.fromUTF8? ⟨b.toArray⟩).isSome

def idChar (b : UInt8) : Bool :=
  decide ((65 ≤ b ∧ b ≤ 90) ∨ (97 ≤ b ∧ b ≤ 122) ∨ (48 ≤ b ∧ b ≤ 57) ∨ b = 95 ∨ b = 45)

def Call.valid (c : Call) : Bool :=
  decide (fits idMax c.id.length) && c.id.all idChar &&
    decide (fits argsMax c.args.length) && text c.args

def Item.valid : Item → Bool
  | .message b => decide (fits replyMax b.length) && text b
  | .call c => c.valid

def Item.encode : Item → Bytes
  | .message b => (Frame.mk 7 b).bytes
  | .call c => [c.tool.tag, c.id.length.toUInt8] ++ c.id ++ le32 c.args.length ++ c.args

def serialize (items : List Item) : Bytes := items.length.toUInt8 :: items.flatMap Item.encode

def bytesField : Bytes → Option (Bytes × Bytes)
  | a :: b :: c :: d :: rest =>
    let n := read32 a b c d
    if n ≤ rest.length then some (rest.take n, rest.drop n) else none
  | _ => none

def itemField : Bytes → Option (Item × Bytes)
  | [] => none
  | tag :: rest => do
    if tag = 7 then
      let (b, tail) ← bytesField rest
      return (.message b, tail)
    let t ← Tool.fromTag tag
    let n :: xs := rest | none
    guard (n.toNat ≤ xs.length)
    let (b, tail) ← bytesField (xs.drop n.toNat)
    return (.call ⟨t, xs.take n.toNat, b⟩, tail)

def itemFields : Nat → Bytes → Option (List Item)
  | 0, [] => some []
  | 0, _ :: _ => none
  | n+1, raw => do
    let (i, rest) ← itemField raw
    let items ← itemFields n rest
    return i :: items

def readItems : Bytes → Option (List Item)
  | [] => none
  | count :: raw =>
    if fits itemMax count.toNat then itemFields count.toNat raw else none

def ValidBatch (seen : List Bytes) (items : List Item) : Prop :=
  fits itemMax items.length ∧ items.all Item.valid = true ∧ (seen ++ ids items).Nodup ∧
  fits replyMax (serialize items).length

instance (s : List Bytes) (items : List Item) : Decidable (ValidBatch s items) := by
  unfold ValidBatch; infer_instance

def validate (seen : List Bytes) (b : Bytes) : Option (List Item) :=
  match readItems b with
  | none => none
  | some items => if ValidBatch seen items ∧ b = serialize items then some items else none

theorem validate_exact {seen : List Bytes} {b : Bytes} {items : List Item}
    (h : validate seen b = some items) :
    ValidBatch seen items ∧ b = serialize items := by
  unfold validate at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  cases h
  assumption

theorem valid_command {seen : List Bytes} {items : List Item} {c : Call}
    (h : ValidBatch seen items) (hm : c ∈ commands items) :
    c.valid = true ∧ c.frame.ok .command ∧ c.id ∉ seen := by
  have hv : c.valid = true := by
    obtain ⟨i, hi, ei⟩ := List.mem_filterMap.mp hm
    have ok := List.all_eq_true.mp h.2.1 i hi
    cases i <;> simp [Item.asCall] at ei
    subst c
    exact ok
  refine ⟨hv, ?_, ?_⟩
  · simp [Call.valid] at hv
    simp [Frame.ok, Call.frame, Pipe.accepts, c.tool.tag_lt, hv.1.2]
  · intro dup
    exact (List.nodup_append.mp h.2.2.1).2.2 _ dup _ (List.mem_map_of_mem hm) rfl

theorem bytesField_roundtrip {b : Bytes} (h : b.length < 2^32) (tail : Bytes) :
    bytesField (le32 b.length ++ b ++ tail) = some (b, tail) := by
  simp [bytesField, le32, le32_exact h]

theorem itemField_roundtrip {i : Item} (h : i.valid = true) (tail : Bytes) :
    itemField (i.encode ++ tail) = some (i, tail) := by
  cases i with
  | message b =>
    have small : b.length < 2^32 := by
      simp only [Item.valid, Bool.and_eq_true] at h
      have bound := of_decide_eq_true h.1
      unfold fits replyMax at bound
      omega
    simp [Item.encode, Frame.bytes, Frame.header, itemField, -List.append_assoc, bytesField_roundtrip small]
  | call c =>
    simp only [Item.valid, Call.valid, Bool.and_eq_true] at h
    have idsBound := of_decide_eq_true h.1.1.1
    have argBound := of_decide_eq_true h.1.2
    unfold fits idMax at idsBound
    unfold fits argsMax at argBound
    have small : c.args.length < 2^32 := by omega
    have hn : c.id.length.toUInt8.toNat = c.id.length := by
      simp only [Nat.toUInt8, UInt8.toNat_ofNat']
      omega
    have notMsg : c.tool.tag ≠ 7 := by cases he : c.tool <;> decide
    simp [Item.encode, itemField, notMsg, Tool.decode_tag, hn, guard,
      bytesField, le32, le32_exact small]

theorem itemFields_roundtrip {items : List Item} (h : items.all Item.valid = true) :
    itemFields items.length (items.flatMap Item.encode) = some items := by
  induction items with
  | nil => rfl
  | cons i items ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp [itemFields, itemField_roundtrip h.1, ih h.2]

theorem validate_complete {seen : List Bytes} {items : List Item} (h : ValidBatch seen items) :
    validate seen (serialize items) = some items := by
  have bound := h.1
  have hn : items.length.toUInt8.toNat = items.length := by
    simp only [Nat.toUInt8, UInt8.toNat_ofNat']
    unfold fits itemMax at bound
    omega
  have read : readItems (serialize items) = some items := by
    simp [readItems, serialize, hn, bound, itemFields_roundtrip h.2.1]
  simp [validate, read, h]

end JobChannel.Harness
