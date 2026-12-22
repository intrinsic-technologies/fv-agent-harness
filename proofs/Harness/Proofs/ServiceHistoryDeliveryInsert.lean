import Harness.Proofs.ServiceHistoryDeliveryIDChar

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

def Inserting (s : X86.State σ) (k j : Nat) :=
  ((stackPtr s).toNat - 120 ≤ j ∧ j < (stackPtr s).toNat - 104) ∨
    (0x100866740 + 65*k ≤ j ∧ j < 0x100866740 + 65*k + 65)

omit [Bindings] in
theorem scale65 (k : Nat) : (word k <<< (6 : Nat)) + word k = word (65*k) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow,show BitVec.twoPow 64 6 = BitVec.ofNat 64 64 from rfl]
  unfold Controller.word
  rw [← BitVec.ofNat_mul,← BitVec.ofNat_add,show k*64+k = 65*k by omega]

end JobChannel.HTTPS.Agent.ServiceElf.History.Machine.Delivery
