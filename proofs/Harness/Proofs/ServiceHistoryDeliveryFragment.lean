import Harness.Proofs.ServiceHistoryDeliveryPublish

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

def spaceLeft (n : Nat) : Nat := 0x3fffff - n
def bounded (n : Nat) (frag : Bytes) := if frag.length ≤ spaceLeft n then frag else []

omit [Bindings] in
theorem spaceXor (small : n < 0x400000) :
    word32 n ^^^ 0x3fffff = word32 (spaceLeft n) := by
  have hn : (BitVec.ofNat 22 n).toNat = n := Nat.mod_eq_of_lt small
  have eq : ((BitVec.ofNat 22 n) ^^^ BitVec.allOnes 22).toNat = spaceLeft n := by
    rw [BitVec.xor_allOnes,BitVec.toNat_not,hn]; rfl
  rw [BitVec.toNat_xor,hn] at eq
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_xor,natWord32 (by omega),natWord32 (by unfold spaceLeft; omega)]
  exact eq

omit [Bindings] in
theorem boundSize (n : Nat) (frag : Bytes) : (bounded n frag).length ≤ spaceLeft n := by
  unfold bounded
  split
  · assumption
  exact Nat.zero_le _

omit [Bindings] in
theorem fitsBounded (small : n < 0x400000) :
    fits (spaceLeft n) (bounded n bs).length ↔
    bs ≠ [] ∧ n + 1 + bs.length ≤ 4 * replyMax := by
  have eq : bs ≠ [] ↔ 0 < bs.length := List.length_pos_iff.symm
  rw [eq]
  change _ ↔ 0 < bs.length ∧ n + 1 + bs.length ≤ 0x400000
  unfold fits bounded spaceLeft
  split
  · omega
  change 0 < 0 ∧ _ ↔ _; omega

variable [Separate σ] [StackModel σ]

end JobChannel.HTTPS.Agent.ServiceElf.History.Machine.Delivery
