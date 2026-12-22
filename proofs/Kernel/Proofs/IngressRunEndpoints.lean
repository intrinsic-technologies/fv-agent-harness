import Kernel.Proofs.IngressRunAddress

namespace Kernel.Proofs.Direct.IngressFilter
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.PacketFilter
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {m : Ram} {id off i : Nat} {f : ByteArray} {cfg : FilterConfig} {x : View}

theorem one_byte (h : RunService.Payload m id off f) (hi : i < f.size) :
    octet m (ptr id off) i = (PacketFilter.byteAt f i).toBitVec.setWidth 32 := by
  rw [octet,payload_load h hi,low32,BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64)]

theorem two_bytes (h : RunService.Payload m id off f) (hi : i+2 ≤ f.size) :
    two m (ptr id off) i = (loadBe16 f i).toUInt32.toBitVec := by
  rw [two,one_byte h (by omega),one_byte h (by omega),← word_bytes]
  have small (a : UInt8) : (a.toBitVec.setWidth 32).toNat = a.toBitVec.toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt]
    exact Nat.lt_trans a.toBitVec.isLt (by decide)
  apply BitVec.eq_of_toNat_eq
  have hi : ((PacketFilter.byteAt f i).toBitVec.setWidth 32 <<< 8).toNat =
      (PacketFilter.byteAt f i).toBitVec.toNat <<< 8 := by
    rw [BitVec.toNat_shiftLeft, small, Nat.mod_eq_of_lt, Nat.shiftLeft_eq]
    have := (PacketFilter.byteAt f i).toBitVec.isLt
    rw [Nat.shiftLeft_eq]
    omega
  rw [BitVec.toNat_or, BitVec.toNat_add, hi, small,
    ← Nat.shiftLeft_add_eq_or_of_lt (PacketFilter.byteAt f (i+1)).toBitVec.isLt, Nat.mod_eq_of_lt]
  have := (PacketFilter.byteAt f i).toBitVec.isLt
  have := (PacketFilter.byteAt f (i+1)).toBitVec.isLt
  rw [Nat.shiftLeft_eq]
  omega

theorem four_bytes (h : RunService.Payload m id off f) (hi : i+4 ≤ f.size) :
    four m (ptr id off) i = (loadBe32 f i).toBitVec := by
  unfold four two
  rw [one_byte h (by omega),one_byte h (by omega),one_byte h (by omega),one_byte h (by omega)]
  simp only [BitVec.shiftLeft_or_distrib,← BitVec.shiftLeft_add]
  rfl

def matchesEndpoints (fc : FilterConfig) (x : ByteArray) : Bool :=
  macMatchesAt x 0 fc.nicMac && macMatchesAt x 6 fc.nextHopMac &&
  (loadBe16 x 12 == 0x0800) && (PacketFilter.byteAt x 14 == 0x45) &&
  ((loadBe16 x 20 &&& (0x3FFF : UInt16)) == 0) && (PacketFilter.byteAt x 23 == 6) &&
  (loadBe32 x 26 == fc.providerIpBe) && (loadBe32 x 30 == fc.localIpBe) &&
  (loadBe16 x 34 == fc.providerPort)

private theorem unfragmented (n : UInt16) :
    n.toUInt32.toBitVec &&& (0x3fff : Word) = 0 ↔ n &&& 0x3fff = 0 := by
  rw [← UInt16.toUInt32_inj, UInt16.toUInt32_and, ← UInt32.toBitVec_inj]
  rfl

theorem header_match (h : RunService.Payload m id off f) (ins : Installed m cfg) (lo : 54 ≤ f.size) :
    headerDiff m (ptr id off) = 0 ↔ matchesEndpoints cfg f = true := by
  rw [headerDiff,two_bytes h (by omega),one_byte h (by omega),two_bytes h (by omega),
    one_byte h (by omega),four_bytes h (by omega),four_bytes h (by omega),two_bytes h (by omega),
    ins.provider,ins.host,ins.port]
  have clear := mac_ok h ins lo
  rw [Bool.and_eq_true] at clear
  have ether (n : UInt16) : n.toUInt32.toBitVec = (0x800 : Word) ↔ n = 0x800 :=
    (UInt32.toBitVec_inj (a := n.toUInt32) (b := (0x800 : UInt16).toUInt32)).trans
      UInt16.toUInt32_inj
  have version (n : UInt8) : n.toBitVec.setWidth 32 = (0x45 : Word) ↔ n = 0x45 :=
    (UInt32.toBitVec_inj (a := n.toUInt32) (b := (0x45 : UInt8).toUInt32)).trans
      UInt8.toUInt32_inj
  have proto (n : UInt8) : n.toBitVec.setWidth 32 = (0x6 : Word) ↔ n = 6 :=
    (UInt32.toBitVec_inj (a := n.toUInt32) (b := (6 : UInt8).toUInt32)).trans
      UInt8.toUInt32_inj
  simp only [or_zero, xor_zero, matchesEndpoints, Bool.and_eq_true, beq_iff_eq,
    clear, unfragmented, ether, version, proto, UInt32.toBitVec_inj, UInt16.toUInt32_inj]

end Kernel.Proofs.Direct.IngressFilter
