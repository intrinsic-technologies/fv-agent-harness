import Harness.Proofs.Broker.PutByte
import Harness.Proofs.Broker.SizeValues
import X86Proofs.Instructions.Add.Generated.Imm8.Triple
import X86Proofs.Instructions.Inc.Generated.R.Triple
import X86Proofs.Instructions.Shr.Generated.Cl.Triple
import X86Proofs.Instructions.Sub.Generated.Imm8.Triple
import Harness.Proofs.Broker.HeaderValues

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
namespace JobChannel.Broker.Linked
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u : X86.State σ}
namespace Binary

variable [DataModel σ] {img : ByteArray} {code : Region} {i j n : Nat}
  {origin last : X86.State σ} {fd : Word32} {raw body : Bytes}

theorem Change.higher {lo hi : Nat} {x : Word} (h : Change s t lo hi)
    (r : Resident s.external x raw) (bound : hi ≤ x.toNat) (fit : x.toNat + raw.length ≤ 2^64) :
    Resident t.external x raw := by
  apply r.kept (Nat.le_refl _)
  intro l ok
  apply h.other
  right
  rw [bump,BitVec.toNat_add_of_lt] <;> simp only [BitVec.toNat_ofNat] <;> omega

end Binary
end JobChannel.Broker.Linked
