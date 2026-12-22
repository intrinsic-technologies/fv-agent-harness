import Harness.Proofs.ServiceHistoryDeliveryInit

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.History.Machine.Delivery
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open ToolsArgs (slotSP libSpill)
open JobChannel.Controller (word word32 natWord32 widen32 shrink32)

variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
  {s t u a b : X86.State σ} {m m' m'' : σ} {x y : Word}
  {P Q : Nat → Prop} {n i j k : Nat} {bs xs ys : Bytes} {c : Region}
variable {r : Routine} {state : History.State} {v : History.State × Bytes} {pc : Nat}
open _root_.JobChannel.Harness
variable {proj body tail : Bytes}

variable {raw : Bytes} {fn : Decoder} {pair : Bytes × Bytes} {items : List Item} {fresh : List Bytes}
variable {acc todo : List Item} {it : Item} {call : Call} {ch : UInt8}

def headerBytes : Item → Bytes
  | .call a => [a.tool.tag,a.id.length.toUInt8] ++ a.id
  | .message _ => [7]

def lengthPos (acc : List Item) (it : Item) := indexOf acc + (headerBytes it).length
def payloadPos (acc : List Item) (it : Item) := lengthPos acc it + 4

section
omit [Bindings]

theorem encoding (it : Item) :
    it.encode = headerBytes it ++ le32 (payload it).length ++ payload it := by
  cases it <;> rfl

theorem indexNext (acc : List Item) (it : Item) :
    indexOf (acc ++ [it]) = payloadPos acc it + (payload it).length := by
  simp only [payloadPos,lengthPos,indexOf,List.flatMap_append,List.flatMap_singleton,
    encoding,List.length_append,show ∀ n, (le32 n).length = 4 from fun _ => rfl]
  omega

theorem scale16 (i : Nat) : word i <<< (4 : Nat) = word (16*i) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow,show BitVec.twoPow 64 4 = BitVec.ofNat 64 16 from rfl]
  unfold Controller.word
  rw [← BitVec.ofNat_mul,Nat.mul_comm]

theorem plusWord (i j : Nat) : word i + word j = word (i+j) := (BitVec.ofNat_add ..).symm
theorem plus32 (i j : Nat) : word32 i + word32 j = word32 (i+j) := (BitVec.ofNat_add ..).symm

theorem plusOne (i : Nat) : word i + 1 = word (i+1) := plusWord i 1
theorem inc32 (i : Nat) : word32 i + 1 = word32 (i+1) := plus32 i 1

theorem diff32 (le : i ≤ j) : word32 j - word32 i = word32 (j-i) := by
  have e : word32 (j-i) + word32 i = word32 j := by rw [plus32,Nat.sub_add_cancel le]
  rw [← e,BitVec.add_sub_cancel]

theorem narrowWord (i : Nat) : (word i).setWidth 32 = word32 i := by
  unfold Controller.word Controller.word32
  rw [BitVec.setWidth_ofNat_of_le (by decide)]

theorem actionOffset (i : Nat) : word (16*i) + ((0x1004666b0 : Word) <<< (0 : Nat)) + 0 = actionPtr i := by
  rw [noOffset,BitVec.shiftLeft_zero,BitVec.add_comm]; rfl

theorem batchOffset (i : Nat) : word i + (batchPtr <<< (0 : Nat)) + 0 = bump batchPtr i := by
  rw [noOffset,BitVec.shiftLeft_zero,BitVec.add_comm]; rfl

theorem byteValue (b : UInt8) : b.toBitVec.setWidth 64 = word b.toNat := by
  exact (by decide +kernel : ∀ x : UInt8, x.toBitVec.setWidth 64 = word x.toNat) b

theorem tagBound (it : Item) : tag it ≤ 7 := by
  cases it with
  | message _ => exact Nat.le_refl _
  | call a => exact Nat.le_of_lt (show a.tool.tag.toNat < 7 from a.tool.tag_lt)

theorem payValid (ok : it.valid = true) :
    fits replyMax (payload it).length ∧ Harness.text (payload it) = true ∧
    (tag it ≤ 6 → (payload it).length ≤ 0x10000) := by
  cases it with
  | message b =>
    simp only [Item.valid,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact ⟨ok.1,ok.2,fun bad => False.elim ((by decide : ¬ 7 ≤ 6) bad)⟩
  | call a =>
    simp only [Item.valid,Call.valid,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact ⟨⟨ok.1.2.1,Nat.le_trans ok.1.2.2 (by decide : argsMax ≤ replyMax)⟩,ok.2,
      fun _ => ok.1.2.2⟩

end

structure AtItem (m : σ) (pair : Bytes × Bytes) (items acc : List Item)
    (it : Item) (todo : List Item) : Prop where
  parts : items = acc ++ it :: todo
  wire : pair.1 = serialize items
  valid : ValidBatch [] items
  bytes : Resident m batchPtr pair.1

section
omit [Bindings] translation events [MemoryModel σ] [DataModel σ]

theorem AtItem.ok (h : AtItem m pair items acc it todo) : it.valid = true := by
  apply List.all_eq_true.mp h.valid.2.1
  rw [h.parts]; simp

theorem AtItem.index (h : AtItem m pair items acc it todo) : acc.length < 8 := by
  have hi : items.length ≤ 8 := h.valid.1.2
  rw [h.parts,List.length_append,List.length_cons] at hi; omega

theorem AtItem.limit (h : AtItem m pair items acc it todo) : pair.1.length ≤ 0x100000 := by
  rw [h.wire]; exact h.valid.2.2.2.2

theorem AtItem.layout (h : AtItem m pair items acc it todo) :
    pair.1 = ([items.length.toUInt8] ++ acc.flatMap Item.encode) ++
      (it.encode ++ todo.flatMap Item.encode) := by
  rw [h.wire,serialize,h.parts,List.flatMap_append,List.flatMap_cons]; rfl

theorem AtItem.remaining (h : AtItem m pair items acc it todo) :
    pair.1.length = indexOf (acc ++ [it]) + (todo.flatMap Item.encode).length := by
  rw [h.layout]
  simp only [indexOf,List.length_append,List.length_singleton,List.flatMap_append,List.flatMap_singleton]
  omega

theorem AtItem.room (h : AtItem m pair items acc it todo) :
    payloadPos acc it + (payload it).length ≤ pair.1.length := by
  rw [h.remaining,indexNext]; omega

theorem AtItem.input (h : AtItem m pair items acc it todo) :
    Resident m (bump batchPtr (indexOf acc)) it.encode := by
  have b := h.bytes
  rw [h.layout] at b
  have data := b.tail.head
  rw [List.length_append,List.length_singleton] at data; exact data

theorem AtItem.tagValue (h : AtItem m pair items acc it todo) :
    (memLoad m (bump batchPtr (indexOf acc)) 8).setWidth 64 = word (tag it) := by
  have val := resident8 h.input 0 (encodedLarge _)
  rw [bump_zero] at val
  rw [val,byteValue]
  cases it <;> rfl

theorem AtItem.encodedBody (h : AtItem m pair items acc it todo) :
    Resident m (bump batchPtr (lengthPos acc it)) (le32 (payload it).length ++ payload it) := by
  have r := h.input
  rw [encoding,List.append_assoc] at r
  rw [lengthPos,bump_add]
  exact r.tail

theorem AtItem.payloadBytes (h : AtItem m pair items acc it todo) :
    Resident m (bump batchPtr (payloadPos acc it)) (payload it) := by
  rw [payloadPos,bump_add]; exact h.encodedBody.tail

end

omit [Bindings] in
theorem batchPos (hi : i ≤ 0x100000) : (bump batchPtr i).toNat = 0x1003666b0 + i :=
  addr _ _ (by change 0x1003666b0 + _ < _; omega)

theorem batchRead (h : Work .receive code s t pc) (lt : i < 0x100000) :
    DataReadable t (bump batchPtr i) 1 :=
  h.saved.live.read (.inl (.inl (by rw [batchPos (by omega)]; omega)))

end JobChannel.HTTPS.Agent.ServiceElf.History.Machine.Delivery
