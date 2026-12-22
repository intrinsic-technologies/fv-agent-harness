import Harness.Proofs.ServiceHistoryDeliveryScan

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
theorem totals (parts : items = acc ++ todo) (wire : pair.1 = serialize items) :
    pair.1.length = indexOf acc + (todo.flatMap Item.encode).length := by
  rw [wire,serialize,parts,List.flatMap_append,List.length_cons,List.length_append,indexOf]
  omega

omit [Bindings] in
theorem eq32 (small : i < 2^32) (bound : j < 2^32) :
    (word32 i == word32 j) = decide (i = j) := by
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq,decide_eq_true_eq]
  constructor
  · intro eq
    have n := congrArg BitVec.toNat eq
    rwa [natWord32 small,natWord32 bound] at n
  exact fun e => congrArg Controller.word32 e

variable [Separate σ] [StackModel σ]

end JobChannel.HTTPS.Agent.ServiceElf.History.Machine.Delivery
