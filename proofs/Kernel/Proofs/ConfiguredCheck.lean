import Kernel.Spec.Guarantees.ConfiguredCheck
import Kernel.Proofs.ConfiguredImage

namespace Kernel.Proofs.Configured
open Kernel.Spec Kernel.Spec.Elf Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

private theorem decode32 (x : UInt32) :
    ((x.toNat >>> 0).toUInt8.toNat + (x.toNat >>> 8).toUInt8.toNat * 256 +
      ((x.toNat >>> 16).toUInt8.toNat + (x.toNat >>> 24).toUInt8.toNat * 256) * 65536).toUInt32 = x := by
  apply UInt32.toNat_inj.mp
  simp only [Nat.toUInt32, UInt32.toNat_ofNat', Nat.toUInt8, UInt8.toNat_ofNat',
    Nat.shiftRight_eq_div_pow]
  have := x.toNat_lt
  omega

private theorem decode16 (x : UInt16) :
    ((x.toNat >>> 0).toUInt8.toNat + (x.toNat >>> 8).toUInt8.toNat * 256).toUInt16 = x := by
  apply UInt16.toNat_inj.mp
  simp only [Nat.toUInt16, UInt16.toNat_ofNat', Nat.toUInt8, UInt8.toNat_ofNat',
    Nat.shiftRight_eq_div_pow]
  have := x.toNat_lt
  omega

theorem decodeBlock (d : Destination) : destinationAt d.bytes 0 = d := by
  have localEq : (baU32LE d.bytes 12).toUInt32 = d.localIp := decode32 d.localIp
  have peerEq : (baU32LE d.bytes 16).toUInt32 = d.peerIp := decode32 d.peerIp
  have portEq : (baU16LE d.bytes 20).toUInt16 = d.peerPort := decode16 d.peerPort
  change Destination.mk d.router (baU32LE d.bytes 12).toUInt32
    (baU32LE d.bytes 16).toUInt32 (baU16LE d.bytes 20).toUInt16 = d
  rw [localEq, peerEq, portEq]

theorem decode (d : Destination) : destinationAt (configuredBytes d) filterOffset = d := by
  refine Eq.trans ?_ (decodeBlock d)
  have zero : baByte (configuredBytes d) filterOffset = baByte d.bytes 0 := block d 0 (by decide)
  simp (disch := decide) only [destinationAt, baU32LE, baU16LE, Nat.add_assoc, Nat.zero_add,
    zero, block d]

theorem accepts_iff (b : ByteArray) :
    acceptsImage b = true ↔ ∃ d, Permitted d ∧ b = (configured d).kernelBytes := by
  simp only [acceptsImage, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  constructor
  · exact fun h => ⟨_, h⟩
  · rintro ⟨d, hd, rfl⟩
    change Permitted (destinationAt (configuredBytes d) filterOffset) ∧
      configuredBytes d = configuredBytes (destinationAt (configuredBytes d) filterOffset)
    rw [decode]
    exact ⟨hd, rfl⟩

theorem testPermitted : Permitted testDestination := by decide

end Kernel.Proofs.Configured
