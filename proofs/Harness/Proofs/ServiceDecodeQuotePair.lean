import Harness.Proofs.ServiceDecodeQuoteUTF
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

def pairCode (x y : Nat) := 0x10000+(x-0xd800)*1024+(y-0xdc00)

def UnicodeCase (s : X86.State σ) (i endPos : Nat) (out : Bytes) : Option (Nat × Bytes) → Prop
  | none => QuoteExit s i endPos none
  | some (n,tail) => QuoteNext s i (endPos-tail.length) tail (out ++ encodeScalar n)

structure HighAt (s t : X86.State σ) (pc i k : Nat) (xs out : Bytes) (n : Nat) : Prop
    extends Reading s t pc i k xs out where
  space : i+1+out.length+4 ≤ k
  high : 0xd800 ≤ n ∧ n ≤ 0xdbff
  unit : dword t 14 = BitVec.ofNat 32 n
  ptr : gpr t 15 = unitSlot s

omit [Bindings] in
theorem pairAdd {x y : Nat} (hi : 0xd800 ≤ x ∧ x ≤ 0xdbff) (lo : 0xdc00 ≤ y ∧ y ≤ 0xdfff) :
    ((BitVec.ofNat 32 x <<< 10) + BitVec.ofNat 32 y + 0xfca02400) =
      BitVec.ofNat 32 (pairCode x y) := by
  unfold pairCode
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add,BitVec.toNat_add,BitVec.toNat_shiftLeft,toWord32 (v := x) (by omega),
    toWord32 (v := y) (by omega),Nat.shiftLeft_eq,BitVec.toNat_ofNat]
  change (((x * 1024 % 4294967296 + y) % 4294967296 + 4238353408) % 4294967296) = _
  omega

variable [Separate σ] [StackModel σ]

end JobChannel.HTTPS.Agent.ServiceElf.Decode
