import Harness.Proofs.ServiceHistoryDeliveryCall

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

def done (state : History.State) (bs : Bytes) (fresh : List Bytes) : History.State × Bytes :=
  ({ state with mode := .done, seen := fresh },bs)

def nextState (state : History.State) (pair : Bytes × Bytes) (items : List Item)
    (fresh : List Bytes) : History.State × Bytes :=
  ({ state with mode := .next items, seen := fresh, provider := state.provider ++ 44 :: pair.2 },pair.1)

def outcome (state : History.State) (pair : Bytes × Bytes) (items : List Item)
    (fresh : List Bytes) : History.State × Bytes :=
  if (commands items).isEmpty then done state pair.1 fresh
  else if pair.2 ≠ [] ∧ state.provider.length + 1 + pair.2.length ≤ 4 * replyMax
  then nextState state pair items fresh
  else close state

structure Ledger (m : σ) (state : History.State) (bs : Bytes) (items : List Item)
    (fresh : List Bytes) : Prop where
  registered : (commands items).isEmpty ≠ true → 0 < fresh.length
  proj : Projection m state.projection
  seen : Seen m fresh
  pending : Pending m items
  bytes : Resident m batchPtr bs
  size : bs.length ≤ 0x100000
  nonempty : bs ≠ []

omit [Bindings] translation events [MemoryModel σ] [DataModel σ] in
theorem Ledger.commandSeen (h : Ledger m state bs items fresh)
    (calls : (commands items).isEmpty ≠ true) :
    (memLoad m 0x1008a7740 32 == 0) = false := by
  have pos := h.registered calls
  have small := h.seen.small
  rw [h.seen.count,Bool.eq_false_iff]
  intro zero
  have eq := congrArg BitVec.toNat (beq_iff_eq.mp zero)
  rw [natWord32 (by omega)] at eq
  exact Nat.ne_of_gt pos eq

theorem Ledger.move (h : Ledger m state bs items fresh) (d : Delta m m' P)
    (lo : Free P 0x100166698 0x100466730) (hi : Free P 0x100866740 0x1008a7744) :
    Ledger m' state bs items fresh := by
  have small := h.size
  have addr : batchPtr.toNat = 0x1003666b0 := rfl
  exact ⟨h.registered,h.proj.move d (lo.part (by decide) (by decide)),h.seen.move d hi,
    h.pending.move d (lo.part (by decide) (by decide)) (hi.part (by decide) (by decide)),
    d.bytes h.bytes (by omega) (lo.part (by omega) (by omega)),h.size,h.nonempty⟩

omit [Bindings] translation events [MemoryModel σ] [DataModel σ] in
theorem Ledger.fields (h : Ledger m state pair.1 items fresh)
    (hist : HistoryBytes m (state.provider ++ 44 :: pair.2)) :
    Fields m (nextState state pair items fresh).1 := by
  refine ⟨h.proj,hist,h.seen,?_,?_⟩
  · intro xs e
    change Mode.next items = Mode.next xs at e
    cases e
    exact h.pending
  intro e
  cases e

variable [StackModel σ] [Separate σ]

end JobChannel.HTTPS.Agent.ServiceElf.History.Machine.Delivery
