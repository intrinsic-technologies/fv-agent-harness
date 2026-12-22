import Harness.Proofs.ServiceHistoryDeliverySearch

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

omit [Bindings] in
theorem nextID (i : Nat) : idPtr i + 1 + 0x41 = idPtr (i+1) + 1 := by
  rw [idPtr,idPtr,Nat.mul_add,Nat.mul_one,bump_add]
  rw [BitVec.add_assoc]
  change bump 0x100866740 (65*i) + _ = bump 0x100866740 (65*i) + 65 + 1
  rw [BitVec.add_assoc]; rfl

variable [StackModel σ]

variable [Separate σ]

end JobChannel.HTTPS.Agent.ServiceElf.History.Machine.Delivery
