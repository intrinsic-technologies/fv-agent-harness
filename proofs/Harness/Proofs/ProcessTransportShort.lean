import Harness.Proofs.ProcessTransportPlaced
import Harness.Proofs.SpecSupport.Network.TCP.Packet

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 650000
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu JobChannel.Network.Fixture

theorem little8 (v : BitVec 8) : little v = [v.toNat.toUInt8] := by
  have all : ∀ x : BitVec 8, little x = [x.toNat.toUInt8] := by decide
  exact all v

theorem shortBytes (v : Word) :
    little (v.extractLsb' 8 8) ++ little (v.setWidth 8) = be16 v.toNat := by
  rw [little8,little8,be16,BitVec.extractLsb'_toNat,BitVec.toNat_setWidth,
    Nat.shiftRight_eq_div_pow,List.cons_append,List.nil_append]
  congr 1
  · apply UInt8.toNat_inj.mp
    simp [Nat.toUInt8]
  · congr 1
    apply UInt8.toNat_inj.mp
    simp [Nat.toUInt8]

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] [Separate σ] {s t u : X86.State σ}
    {i j : Nat} {x y : Word}

theorem putShort (v : Word) (first : PacketStore s t i x (v.extractLsb' 8 8))
    (last : PacketStore t u j y (v.setWidth 8)) (adj : y.toNat = x.toNat+1) :
    Placed s u x (be16 v.toNat) := by
  rw [← shortBytes]
  exact (placed first).append (placed last) (by rw [little_length]; exact adj)

end JobChannel.HTTPS.Agent.ServiceElf.Transport
