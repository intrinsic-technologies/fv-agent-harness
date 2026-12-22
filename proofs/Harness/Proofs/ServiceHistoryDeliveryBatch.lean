import Harness.Proofs.ServiceHistoryDeliveryMemory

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

omit [Bindings] in
theorem encodedLarge (it : Item) : 0 < it.encode.length := by
  cases it <;> simp [Item.encode,Frame.bytes,Frame.header,le32]

omit [Bindings] in
theorem nontrivial (v : ValidBatch [] items) : 1 < (serialize items).length := by
  have pos := v.1.1
  cases items with
  | nil => exact False.elim (Nat.lt_irrefl 0 pos)
  | cons it rest =>
    rw [serialize,List.length_cons,List.flatMap_cons,List.length_append]
    have := encodedLarge it; omega

end JobChannel.HTTPS.Agent.ServiceElf.History.Machine.Delivery
