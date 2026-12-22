import Harness.Proofs.ServiceHistoryDeliveryComma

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
theorem emptyTest (ok : items.length ≤ 8) :
    (word32 (commands items).length == 0) = (commands items).isEmpty := by
  have count : (commands items).length ≤ items.length := List.length_filterMap_le _ _
  have test : (word32 (commands items).length == 0) = true ↔ (commands items).length = 0 := by
    rw [beq_iff_eq]
    constructor
    · intro h
      have := congrArg BitVec.toNat h
      rw [natWord32 (by omega)] at this; exact this
    intro h; rw [h]; rfl
  apply Bool.eq_iff_iff.mpr
  rw [test]; simp

variable [Separate σ] [StackModel σ]

end JobChannel.HTTPS.Agent.ServiceElf.History.Machine.Delivery
