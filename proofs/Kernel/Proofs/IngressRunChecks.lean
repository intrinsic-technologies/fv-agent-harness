import Kernel.Proofs.IngressRunCount

namespace Kernel.Proofs.Direct.IngressFilter
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.PacketFilter
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {m : Ram} {id off : Nat} {f : ByteArray} {cfg : FilterConfig} {x : View}

def tcpCount (x : ByteArray) : Nat := (loadBe16 x 16).toNat - 20

def headerOk (fc : FilterConfig) (x : ByteArray) : Bool :=
  let total := (loadBe16 x 16).toNat
  let off := (PacketFilter.byteAt x 46 >>> 4).toNat
  matchesEndpoints fc x && decide (40 ≤ total) && decide (14 + total ≤ x.size) &&
    decide (5 ≤ off) && decide (4 * off ≤ tcpCount x)

private theorem widened (n : UInt16) :
    n.toUInt32.toBitVec = BitVec.ofNat 32 n.toNat := by
  apply BitVec.eq_of_toNat_eq
  rw [UInt32.toNat_toBitVec, UInt16.toNat_toUInt32, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_trans n.toNat_lt (by decide))]

private theorem offset (a : UInt8) :
    a.toBitVec.setWidth 32 >>> 4 = BitVec.ofNat 32 (a >>> 4).toNat := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    UInt8.toNat_toBitVec, Nat.mod_eq_of_lt (Nat.lt_trans a.toNat_lt (by decide)),
    Nat.mod_eq_of_lt (Nat.lt_trans (a >>> 4).toNat_lt (by decide)), UInt8.toNat_shiftRight]
  rfl

private theorem scaled (n : Nat) :
    BitVec.ofNat 32 n <<< 2 = BitVec.ofNat 32 (4*n) := by
  rw [Nat.mul_comm, BitVec.ofNat_mul, BitVec.shiftLeft_eq_mul_twoPow]
  rfl

private theorem clampEq (n : UInt16) :
    clamped (BitVec.ofNat 32 n.toNat) =
      BitVec.ofNat 32 (n.toNat - 20) := by
  have h : n.toBitVec.setWidth 32 = BitVec.ofNat 32 n.toNat := widened n
  have cap := clamp n
  rw [h] at cap
  exact cap

private theorem lengthSigns (x : ByteArray) (m : BitVec 32) (bound : x.size ≤ 1514) :
    let t := (loadBe16 x 16).toNat
    let d := (PacketFilter.byteAt x 46 >>> 4).toNat
    m ||| sign t 40 ||| sign x.size (14+t) ||| sign d 5 ||| sign (tcpCount x) (4*d) = 0 ↔
      (((m = 0 ∧ 40 ≤ t) ∧ 14+t ≤ x.size) ∧ 5 ≤ d) ∧ 4*d ≤ tcpCount x := by
  obtain ⟨a, b, d, e⟩ := length_tests (loadBe16 x 16) (PacketFilter.byteAt x 46) bound
  simp only [tcpCount, or_zero, a, b, d, e]

theorem check_mask (h : RunService.Payload m id off f) (ins : Installed m cfg)
    (lo : 54 ≤ f.size) (hi : f.size ≤ 1514) :
    allChecks m (ptr id off) (BitVec.ofNat 32 f.size) = 0 ↔ headerOk cfg f = true := by
  have upper (n : Nat) : BitVec.ofNat 32 n + 14 = BitVec.ofNat 32 (14+n) := by
    rw [Nat.add_comm,BitVec.ofNat_add]
    rfl
  unfold allChecks
  dsimp only
  rw [offsetMask,lengthMask,two_bytes h (by omega),widened,clampEq,
    dataOffset,one_byte h (by omega),offset,scaled,upper]
  have test := lengthSigns f (headerDiff m (ptr id off)) hi
  rw [header_match h ins lo] at test
  simp only [headerOk,Bool.and_eq_true,decide_eq_true_eq]
  exact test

structure CheckedHeader (x : View) (cfg : FilterConfig) (f : ByteArray) (y : View) : Prop where
  ip : y.pc = 0x207699
  mask : low32 y.regs[8] = 0 ↔ headerOk cfg f = true
  tcp : low32 y.regs[11] = BitVec.ofNat 32 (tcpCount f)
  keep : KeepsRegs [0,1,8,9,11] x.regs y.regs
  ram : y.ram = x.ram

theorem throughHeader (h : RunService.Payload x.ram id off f)
    (hid : id < 32) (fits : off + f.size ≤ 2048) (lo : 54 ≤ f.size) (hi : f.size ≤ 1514)
    (ins : Installed x.ram cfg) (present : Present x.ram)
    (ip : x.pc = 0x207570) (data : x.regs[6] = ptr id off) (config : x.regs[7] = cfgPtr)
    (len : x.regs[2] = bump f.size) :
    Leaf (RxPost.Buffer id) checkPCs x (CheckedHeader x cfg f) := by
  have src := Header.ofPayload h hid fits lo present data config
  refine (src.checks ip).weaken fun _ out => ⟨out.ip,?_,?_,out.keep,out.ram⟩
  · have size : low32 x.regs[2] = BitVec.ofNat 32 f.size := by
      rw [len,low32,bump,BitVec.setWidth_ofNat_of_le (by decide : 32 ≤ 64)]
    rw [out.mask,size,check_mask h ins lo hi]
  · rw [out.tcp,two_bytes h (by omega),widened]
    exact clampEq _

end Kernel.Proofs.Direct.IngressFilter
