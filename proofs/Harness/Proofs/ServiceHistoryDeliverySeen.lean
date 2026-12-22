import Harness.Proofs.ServiceHistoryDeliveryInsert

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

def NewID (s : X86.State σ) (k j : Nat) :=
  Inserting s k j ∨ (0x1008a7740 ≤ j ∧ j < 0x1008a7744)

theorem extendedSeen (old : Seen m fresh) (room : fresh.length < 4096)
    (d : Delta m m' (NewID s fresh.length)) (sp : Space s 2304)
    (count : memLoad m' 0x1008a7740 32 = word32 (fresh.length+1))
    (id : Identity m' fresh.length bs) : Seen m' (fresh ++ [bs]) := by
  unfold Space at sp
  refine ⟨by rw [List.length_append,List.length_singleton]; exact count,
    by rw [List.length_append,List.length_singleton]; omega,?_⟩
  intro i hi
  by_cases lt : i < fresh.length
  · rw [List.getElem_append_left lt]
    have pos := idAddr i (by omega)
    exact (old.records i lt).move d (by unfold Free NewID Inserting; intros; omega)
  rw [List.length_append,List.length_singleton] at hi
  obtain rfl : i = fresh.length := by omega
  simpa using id

end JobChannel.HTTPS.Agent.ServiceElf.History.Machine.Delivery
