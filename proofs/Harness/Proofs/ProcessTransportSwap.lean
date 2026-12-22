import Harness.Proofs.ProcessTransportShort

set_option autoImplicit false
set_option maxHeartbeats 400000
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Network.Fixture

theorem byteLane (x : BitVec 32) (i : Nat) :
    storedByte x i = (lane 8 x i).toNat.toUInt8 := by
  apply UInt8.toNat_inj.mp
  simp [storedByte,lane,BitVec.extractLsb'_toNat,Nat.toUInt8,Nat.mul_comm i 8]

theorem swappedByte (x : BitVec 32) (i : Nat) (hi : i < 4) :
    storedByte (bswapSpec x) i = storedByte x (3-i) := by
  rw [byteLane,bswapSpec,lane_ofLanes _ _ hi,byteLane]

theorem littleSwap (x : BitVec 32) :
    little (bswapSpec x) = be32 x.toNat := by
  have raw : little (bswapSpec x) =
      [storedByte x 3,storedByte x 2,storedByte x 1,storedByte x 0] := by
    change [storedByte (bswapSpec x) 0,storedByte (bswapSpec x) 1,
      storedByte (bswapSpec x) 2,storedByte (bswapSpec x) 3] = _
    rw [swappedByte _ 0 (by decide),swappedByte _ 1 (by decide),
      swappedByte _ 2 (by decide),swappedByte _ 3 (by decide)]
  rw [raw]
  simp only [storedByte,be32,be16,Nat.shiftRight_eq_div_pow,Nat.div_div_eq_div_mul]
  rw [show 2 ^ (8 * 0) = (1 : Nat) by decide,Nat.div_one]
  rfl

end JobChannel.HTTPS.Agent.ServiceElf.Transport
