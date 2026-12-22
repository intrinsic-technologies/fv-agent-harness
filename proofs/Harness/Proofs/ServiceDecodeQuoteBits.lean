import Harness.Proofs.ServiceDecodeQuoteHex
set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000
namespace JobChannel.HTTPS.Agent.ServiceElf.Decode
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open _root_.JobChannel.Harness
open ToolsArgs (slotSP savedMemory libSpill writePrefix)
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
  {s t u v : X86.State σ} {m m' : σ} {i j k a stop pc : Nat} {x : Word}
  {raw buf bs xs ys : Bytes} {chunks : List Bytes}

variable {P Q : Nat → Prop} {c : Region} {ancestor : X86.State σ} {n l : Nat}
variable {seen : List Bytes} {opt : Option Bytes} {v : Nat}
open _root_.JobChannel.Harness.Tools
open ToolsArgs (hex4 HexResult escapeByte encodeScalar stringLoop)
variable {b z : UInt8} {out tail left : Bytes} {fuel : Nat} {y : Word}

omit [Bindings] in
theorem toWord32 {v : Nat} (le : v ≤ 0x10ffff) :
    (BitVec.ofNat 32 v).toNat = v := by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]

omit [Bindings] in
theorem six (x : BitVec 32) (n : Nat) :
    ((x >>> n) &&& (63 : BitVec 32)) = BitVec.ofNat 32 (x.toNat / 2^n % 64) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,BitVec.toNat_ofNat]
  change (x.toNat / 2^n &&& (2^6 - 1)) = _
  rw [Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt (by omega : x.toNat / 2^n % 64 < 2^32)]

omit [Bindings] in
theorem encodeBits : ∀ j : Fin 64,
    let x := BitVec.ofNat 32 j.val
    (j.val < 32 → ((x ||| 224).setWidth 64).setWidth 8 = (UInt8.ofNat (j.val+224)).toBitVec) ∧
    ((x ||| 128).setWidth 64).setWidth 8 = (UInt8.ofNat (j.val+128)).toBitVec ∧
    (((x ||| 64).setWidth 64).setWidth 8 ||| 128) = (UInt8.ofNat (j.val+192)).toBitVec ∧
    (((x ||| 0).setWidth 64).setWidth 8 ||| 128) = (UInt8.ofNat (j.val+128)).toBitVec ∧
    (j.val < 16 → ((x.setWidth 64).setWidth 8 ||| 240) = (UInt8.ofNat (j.val+240)).toBitVec) := by decide

variable [Separate σ]
open ToolsArgs (narrow32)

end JobChannel.HTTPS.Agent.ServiceElf.Decode
