import Harness.Proofs.ServiceHistoryDeliveryAdvance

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

def idStart (acc : List Item) := indexOf acc + 2
def idSource (acc : List Item) := bump batchPtr (idStart acc)

section
omit [Bindings]

theorem idEnd (acc : List Item) (c : Call) :
    lengthPos acc (.call c) = idStart acc + c.id.length := by
  simp only [lengthPos,idStart,headerBytes,List.length_append]
  change indexOf acc + (2 + _) = _; omega

theorem byteNat (small : i < 256) : (BitVec.ofNat 8 i).toNat = i := Nat.mod_eq_of_lt small

theorem byteWide (small : i < 256) : (BitVec.ofNat 8 i).setWidth 64 = word i := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth_of_le (by decide),byteNat small,Controller.natWord (by omega)]

theorem subOne (x : Word) : x + 1 + 0xffffffffffffffff = x := by
  rw [BitVec.add_assoc]; exact noOffset _

theorem idFits (good : fits idMax i) :
    ¬ ((word i + 0xffffffffffffffbf).setWidth 32).toNat < 0xffffffc0 := by
  change 0 < i ∧ i ≤ 64 at good
  rw [BitVec.toNat_setWidth,BitVec.toNat_add,Controller.natWord (by omega),
    show (0xffffffffffffffbf : Word).toNat = 0xffffffffffffffbf by decide]
  omega

end

section
omit [Bindings] translation events [MemoryModel σ] [DataModel σ]

theorem AtItem.idOk (h : AtItem m pair items acc (.call call) todo) :
    fits idMax call.id.length ∧ call.id.all idChar = true := by
  have ok := h.ok
  simp only [Item.valid,Call.valid,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact ok.1.1

theorem AtItem.idRoom (h : AtItem m pair items acc (.call call) todo) :
    idStart acc + call.id.length + 4 ≤ pair.1.length := by
  have ok := h.room
  rw [payloadPos,idEnd] at ok; omega

theorem AtItem.lenByte (h : AtItem m pair items acc (.call call) todo) :
    memLoad m (bump batchPtr (indexOf acc+1)) 8 = BitVec.ofNat 8 call.id.length := by
  rw [bump_add]
  exact resident8 h.input 1 (by simp [Item.encode])

theorem AtItem.idBytes (h : AtItem m pair items acc (.call call) todo) :
    Static m (idSource acc) call.id := by
  have size := h.limit
  have room := h.idRoom
  have pos : (idSource acc).toNat = 0x1003666b0 + idStart acc := batchPos (by omega)
  have input := h.input
  rw [Item.encode] at input
  refine ⟨⟨.inl (.inl (by omega)),?_⟩,by omega⟩
  rw [idSource,idStart,bump_add]
  exact input.head.head.tail

end

def Scratch (s : X86.State σ) (j : Nat) :=
  ((stackPtr s).toNat - 120 ≤ j ∧ j < (stackPtr s).toNat - 104) ∨
  ((stackPtr s).toNat - 96 ≤ j ∧ j < (stackPtr s).toNat - 88) ∨
  ((stackPtr s).toNat - 72 ≤ j ∧ j < (stackPtr s).toNat - 64)

theorem Current.scratch [Separate σ] (h : Current s m state raw pair items acc it todo fresh)
    (d : Delta m m' (Scratch s)) (sp : Space s 2304) :
    Current s m' state raw pair items acc it todo fresh := by
  have depthOK := sp
  unfold Space at depthOK
  have i := h.item.index
  have pos := actionAddr acc.length i
  have change : Delta m m' (Iteration s acc.length fresh.length) :=
    d.widen (by unfold Iteration Scratch; intros; omega)
  exact ⟨h.fixed.move change sp,h.parts,h.seen.move d (by unfold Free Scratch; intros; omega),
    h.previous.move change sp (Nat.le_refl _) h.seen.small,
    h.count.move d sp (by unfold Free Scratch; intros; omega),
    h.index.move d sp (by unfold Free Scratch; intros; omega),
    (d.load _ _ (by omega) (by unfold Scratch; intros; omega)).trans h.kind⟩

structure Checking (s : X86.State σ) (m : σ) (state : History.State) (raw : Bytes)
    (pair : Bytes × Bytes) (items acc : List Item) (call : Call) (todo : List Item)
    (fresh : List Bytes) : Prop extends Current s m state raw pair items acc (.call call) todo fresh where
  stride : Cell s m 12 (word (16*acc.length))
  room : fresh.length < 4096

end JobChannel.HTTPS.Agent.ServiceElf.History.Machine.Delivery
