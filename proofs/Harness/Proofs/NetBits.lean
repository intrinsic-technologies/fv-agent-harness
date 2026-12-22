import Harness.Proofs.NetPacket

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.Low
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax
open X86.Machine.Bindings.PhysicalAccess
variable {s t : Cpu} {root a x : BitVec 64} {m : Uart.Bus} {n : Nat}
open Harness.Spec.Runtime Kernel.Spec.PinnedKernel Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
variable {p q : Word} {r : KernelRun} {bs : List UInt8} {i : Nat}
open Device
variable {k : Nat} {v : BitVec n} {bus : Device.Bus}

open Pipes Loop

namespace Net
open Kernel.Spec.PacketFilter
open _root_.JobChannel.HTTPS.Agent.Low.Direct (Flow Protected)
variable {l u : Nat} {sp ret w : Word} {P Q : Word → Prop}

open Harness.Spec.IngressFilter
abbrev B := BitVec 32
abbrev oct := PacketFilter.byteAt
abbrev dword (r : KernelRun) (k : Nat) (j : BitVec 5) := (R r k j).setWidth 32
def tcpCount (f : ByteArray) := (loadBe16 f 16).toNat - 20

theorem narrow32 {n : Nat} (v : BitVec n) :
    (v.setWidth 64).setWidth 32 = v.setWidth 32 := BitVec.setWidth_setWidth (by omega)

theorem narrow16 {n : Nat} (v : BitVec n) :
    (v.setWidth 64).setWidth 16 = v.setWidth 16 := BitVec.setWidth_setWidth (by omega)

theorem narrow8 {n : Nat} (v : BitVec n) :
    (v.setWidth 64).setWidth 8 = v.setWidth 8 := BitVec.setWidth_setWidth (by omega)

theorem sum32 (x y : Word) : (x+y).setWidth 32 = x.setWidth 32 + y.setWidth 32 :=
  BitVec.setWidth_add _ _ (by decide)

theorem truncNat (i : Nat) : (BitVec.ofNat 64 i).setWidth 32 = BitVec.ofNat 32 i := by simp

theorem extendNat (i : Nat) (hi : i < 2^32) :
    (BitVec.ofNat 32 i).setWidth 64 = BitVec.ofNat 64 i := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hi]

theorem nat32 (i : Nat) (hi : i < 2^32) : (BitVec.ofNat 32 i).toNat = i := by
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt hi]

theorem nat64 (i : Nat) (hi : i < 2^64) : (BitVec.ofNat 64 i).toNat = i := by
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt hi]

theorem cmpB {n : Nat} (x y : BitVec n) :
    condHolds 2 (cmpSpec x y) = decide (x.toNat < y.toNat) := rfl

theorem cmpAE {n : Nat} (x y : BitVec n) :
    condHolds 3 (cmpSpec x y) = decide (y.toNat ≤ x.toNat) := by
  change (!decide (x.toNat < y.toNat)) = _
  rw [Bool.eq_iff_iff, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]; omega

theorem cmpE {n : Nat} (x y : BitVec n) :
    condHolds 4 (cmpSpec x y) = decide (x = y) := by
  rw [condHolds_4,cmpSpec_ZF,Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_eq]

theorem cmpNE {n : Nat} (x y : BitVec n) :
    condHolds 5 (cmpSpec x y) = decide (x ≠ y) := by
  rw [condHolds_5,←condHolds_4,cmpE]; simp

theorem cmpA {n : Nat} (x y : BitVec n) :
    condHolds 7 (cmpSpec x y) = decide (y.toNat < x.toNat) := by
  rw [condHolds_7,←condHolds_2,←condHolds_4,cmpB,cmpE,Bool.eq_iff_iff]
  simp only [Bool.not_eq_true',Bool.or_eq_false_iff,decide_eq_false_iff_not,
    decide_eq_true_eq,← BitVec.toNat_inj]
  omega

theorem answerEq (c : Bool) : mergeGPR 8 (if c then 1 else 0) 0 = answer c := by
  cases c <;> rfl

theorem or_zero (a b : BitVec 32) : a ||| b = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro eq
    have bits (i : Nat) : a.getLsbD i = false ∧ b.getLsbD i = false := by
      have bit := congrArg (fun w : BitVec 32 => w.getLsbD i) eq
      change (a ||| b).getLsbD i = (0#32).getLsbD i at bit
      simpa only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] using bit
    constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;>
      change _ = (0#32).getLsbD i <;> rw [BitVec.getLsbD_zero]
    · exact (bits i).1
    · exact (bits i).2
  · rintro ⟨rfl, rfl⟩
    rfl

theorem xor_zero (a b : BitVec 32) : a ^^^ b = 0 ↔ a = b := by
  constructor
  · intro eq
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have bit := congrArg (fun w : BitVec 32 => w.getLsbD i) eq
    simp only [BitVec.getLsbD_xor] at bit
    cases h : a.getLsbD i <;> cases g : b.getLsbD i <;> simp_all
  · rintro rfl
    exact BitVec.xor_self

def carry (v : BitVec 32) : BitVec 32 := (v >>> 16) + (v &&& 0xffff#32)

def folded (v : BitVec 32) : BitVec 32 := (~~~(carry (carry v))) &&& 0xffff#32

private theorem carryEq (n : UInt32) :
    carry n.toBitVec = ((n &&& (0xffff : UInt32)) + (n >>> (16 : UInt32))).toBitVec := by
  rw [carry, BitVec.add_comm]
  rfl

private theorem lowClear (v : BitVec 32) :
    v &&& 0xffff#32 = 0 ↔ v.setWidth 16 = 0 := by
  rw [← BitVec.toNat_inj, ← BitVec.toNat_inj (x := v.setWidth 16),
    BitVec.toNat_and, BitVec.toNat_setWidth]
  change v.toNat &&& (2^16 - 1) = 0 ↔ v.toNat % 2^16 = 0
  rw [Nat.and_two_pow_sub_one_eq_mod]

theorem foldedClear (n : UInt32) : folded n.toBitVec = 0 ↔ csumFold n = 0 := by
  rw [folded, carryEq, carryEq, lowClear, BitVec.setWidth_not (by decide : 16 ≤ 32),
    ← UInt16.toBitVec_inj]
  rfl

theorem widened (n : UInt16) :
    n.toUInt32.toBitVec = BitVec.ofNat 32 n.toNat := by
  apply BitVec.eq_of_toNat_eq
  rw [UInt32.toNat_toBitVec, UInt16.toNat_toUInt32, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_trans n.toNat_lt (by decide))]

theorem offset (a : UInt8) :
    a.toBitVec.setWidth 32 >>> 4 = BitVec.ofNat 32 (a >>> 4).toNat := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    UInt8.toNat_toBitVec, Nat.mod_eq_of_lt (Nat.lt_trans a.toNat_lt (by decide)),
    Nat.mod_eq_of_lt (Nat.lt_trans (a >>> 4).toNat_lt (by decide)), UInt8.toNat_shiftRight]
  rfl

theorem scaled (n : Nat) :
    BitVec.ofNat 32 n <<< 2 = BitVec.ofNat 32 (4*n) := by
  rw [Nat.mul_comm, BitVec.ofNat_mul, BitVec.shiftLeft_eq_mul_twoPow]
  rfl

theorem clampEq (n : UInt16) :
    (BitVec.ofNat 32 n.toNat - 20#32) &&&
      (((BitVec.ofNat 32 n.toNat - 20#32) >>> 31) - 1#32) =
      BitVec.ofNat 32 (n.toNat - 20) := by
  have h : n.toBitVec.setWidth 32 = BitVec.ofNat 32 n.toNat := widened n
  have cap := clamp n
  rw [h] at cap
  exact cap

theorem lengthMask (x : ByteArray) (m : BitVec 32) (bound : x.size ≤ 1514) :
    let t := (loadBe16 x 16).toNat
    let d := (oct x 46 >>> 4).toNat
    m ||| sign t 40 ||| sign x.size (14+t) ||| sign d 5 ||| sign (tcpCount x) (4*d) = 0 ↔
      (((m = 0 ∧ 40 ≤ t) ∧ 14+t ≤ x.size) ∧ 5 ≤ d) ∧ 4*d ≤ tcpCount x := by
  obtain ⟨a, b, d, e⟩ := length_tests (loadBe16 x 16) (oct x 46) bound
  simp only [tcpCount, or_zero, a, b, d, e]

theorem pair (x : ByteArray) (i : Nat) :
    (oct x i).toBitVec.setWidth 32 <<< 8 ||| (oct x (i+1)).toBitVec.setWidth 32 =
      (loadBe16 x i).toUInt32.toBitVec := by
  rw [← word_bytes]
  have small (a : UInt8) : (a.toBitVec.setWidth 32).toNat = a.toBitVec.toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt]
    exact Nat.lt_trans a.toBitVec.isLt (by decide)
  apply BitVec.eq_of_toNat_eq
  have hi : ((oct x i).toBitVec.setWidth 32 <<< 8).toNat =
      (oct x i).toBitVec.toNat <<< 8 := by
    rw [BitVec.toNat_shiftLeft, small, Nat.mod_eq_of_lt, Nat.shiftLeft_eq]
    have := (oct x i).toBitVec.isLt
    rw [Nat.shiftLeft_eq]
    omega
  rw [BitVec.toNat_or, BitVec.toNat_add, hi, small,
    ← Nat.shiftLeft_add_eq_or_of_lt (oct x (i+1)).toBitVec.isLt, Nat.mod_eq_of_lt]
  have := (oct x i).toBitVec.isLt
  have := (oct x (i+1)).toBitVec.isLt
  rw [Nat.shiftLeft_eq]
  omega

theorem address (x : ByteArray) (i : Nat) :
    ((((((oct x i).toBitVec.setWidth 32 <<< 8) ||| (oct x (i+1)).toBitVec.setWidth 32) <<< 8) |||
      (oct x (i+2)).toBitVec.setWidth 32) <<< 8) ||| (oct x (i+3)).toBitVec.setWidth 32 =
      (loadBe32 x i).toBitVec := by
  simp only [BitVec.shiftLeft_or_distrib, ← BitVec.shiftLeft_add]
  rfl

theorem le2val (a b : UInt8) : (le2 a b).toNat = a.toNat + 256*b.toNat := by
  rw [le2, BitVec.or_comm,BitVec.toNat_or,BitVec.toNat_shiftLeft,BitVec.toNat_setWidth,
    BitVec.toNat_setWidth,UInt8.toNat_toBitVec,UInt8.toNat_toBitVec,
    Nat.mod_eq_of_lt (Nat.lt_trans a.toNat_lt (by decide)),
    Nat.mod_eq_of_lt (Nat.lt_trans b.toNat_lt (by decide)),Nat.mod_eq_of_lt,
    ← Nat.shiftLeft_add_eq_or_of_lt a.toNat_lt,Nat.shiftLeft_eq]
  · omega
  · rw [Nat.shiftLeft_eq]; have := b.toNat_lt; omega

theorem le4val (a b c d : UInt8) : (le4 a b c d).toNat =
    a.toNat + 256*b.toNat + 65536*c.toNat + 16777216*d.toNat := by
  have small (v : UInt8) : (v.toBitVec.setWidth 32).toNat = v.toNat := by
    rw [BitVec.toNat_setWidth,UInt8.toNat_toBitVec,Nat.mod_eq_of_lt (Nat.lt_trans v.toNat_lt (by decide))]
  have add (x : B) (v : UInt8) (i : Nat) (hi : x.toNat < 2^i) (up : i ≤ 24) :
      (x ||| (v.toBitVec.setWidth 32 <<< i)).toNat = x.toNat + 2^i*v.toNat := by
    rw [BitVec.or_comm,BitVec.toNat_or,BitVec.toNat_shiftLeft,small,Nat.mod_eq_of_lt,
      ← Nat.shiftLeft_add_eq_or_of_lt hi,Nat.shiftLeft_eq,Nat.mul_comm,Nat.add_comm]
    rw [Nat.shiftLeft_eq]
    have h := Nat.mul_le_mul_left v.toNat (Nat.pow_le_pow_right (by decide : 0 < 2) up)
    have := v.toNat_lt
    omega
  have := a.toNat_lt
  have := b.toNat_lt
  have := c.toNat_lt
  have lo := add (a.toBitVec.setWidth 32) b 8 (by rw [small]; omega) (by decide)
  have mid := add (a.toBitVec.setWidth 32 ||| (b.toBitVec.setWidth 32 <<< 8)) c 16
    (by rw [lo,small]; omega) (by decide)
  rw [le4,add _ d 24 (by rw [mid,lo,small]; omega) (by decide),mid,lo,small]

theorem le2eq (a b c d : UInt8) :
    (le2 a b).setWidth 32 = (le2 c d).setWidth 32 ↔ a = c ∧ b = d := by
  constructor
  · intro h
    have same := congrArg (BitVec.setWidth 16) h
    simp only [BitVec.setWidth_setWidth (by decide : ¬ (32 < 16 ∧ 32 < 16)),BitVec.setWidth_eq,
      ← BitVec.toNat_inj,le2val] at same
    have := a.toNat_lt
    have := c.toNat_lt
    rw [←UInt8.toNat_inj,←UInt8.toNat_inj (a := b)]
    omega
  · rintro ⟨rfl,rfl⟩; rfl

theorem le4eq (a b c d e g h j : UInt8) :
    le4 a b c d = le4 e g h j ↔ a = e ∧ b = g ∧ c = h ∧ d = j := by
  constructor
  · intro same
    rw [←BitVec.toNat_inj,le4val,le4val] at same
    have := a.toNat_lt
    have := b.toNat_lt
    have := c.toNat_lt
    have := e.toNat_lt
    have := g.toNat_lt
    have := h.toNat_lt
    simp only [← UInt8.toNat_inj]
    omega
  · rintro ⟨rfl,rfl,rfl,rfl⟩; rfl

theorem swap (f : ByteArray) (i : Nat) :
    (mergeGPR 16 ((le2 (oct f i) (oct f (i+1))).rotateLeft 8) ((le2 (oct f i) (oct f (i+1))).setWidth 64)).setWidth 16 =
    (loadBe16 f i).toBitVec := by
  rw [X86Proofs.Refine.setWidth_mergeGPR _ _ (Nat.le_refl _) (by decide),BitVec.setWidth_eq]
  change _ = ((oct f i).toBitVec.setWidth 16 <<< 8 ||| (oct f (i+1)).toBitVec.setWidth 16)
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [le2,BitVec.getLsbD_rotateLeft,BitVec.getLsbD_or,BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_setWidth]
  by_cases low : j < 8
  · simp [low, hj, show 8 + j < 16 by omega]
  · have big : (oct f (i+1)).toBitVec.getLsbD j = false := by
      rw [BitVec.getLsbD_eq_getElem?_getD, getElem?_neg (oct f (i+1)).toBitVec j low]; rfl
    simp [low,hj,show j-8 < 8 by omega,big]

end Net
end JobChannel.HTTPS.Agent.Low
