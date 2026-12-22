import Harness.Proofs.ServiceHistoryDeliveryWire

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

structure Current (s : X86.State σ) (m : σ) (state : History.State) (raw : Bytes)
    (pair : Bytes × Bytes) (items acc : List Item) (it : Item) (todo : List Item)
    (fresh : List Bytes) : Prop where
  fixed : Stable s m state raw pair items
  parts : items = acc ++ it :: todo
  seen : Seen m fresh
  previous : PrefixAt m acc fresh.length
  count : Count s m (commands acc).length
  index : Cell s m 13 (word acc.length)
  kind : memLoad m (actionPtr acc.length) 32 = word32 (tag it)

omit [Bindings] translation events [MemoryModel σ] [DataModel σ] in
theorem Current.item (h : Current s m state raw pair items acc it todo fresh) :
    AtItem m pair items acc it todo := ⟨h.parts,h.fixed.wire,h.fixed.valid,h.fixed.bytes⟩

def branch : Item → Nat
  | .message _ => 0x2dfe
  | .call _ => 0x2cb4

structure Tagged (s t : X86.State σ) (state : History.State) (raw : Bytes)
    (pair : Bytes × Bytes) (items acc : List Item) (it : Item) (todo : List Item)
    (fresh : List Bytes) : Prop extends Guarded .receive code s t (branch it) where
  cur : Current s t.external state raw pair items acc it todo fresh
  pos : gpr t 13 = word (indexOf acc)
  batch : gpr t 12 = batchPtr
  base : gpr t 2 = 0x1004666b0
  size : gpr t 15 = word pair.1.length
  stride : gpr t 1 = word (16*acc.length)
  next : gpr t 3 = word (indexOf acc + 1)

omit [Bindings] in
theorem select (it : Item) :
    (if ((word (tag it)).setWidth 8 == 7) then 0x2dfe else 0x2cb4) = branch it := by
  cases it with
  | message _ => rfl
  | call a => obtain ⟨tool,id,args⟩ := a; cases tool <;> rfl

end JobChannel.HTTPS.Agent.ServiceElf.History.Machine.Delivery
