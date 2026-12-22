import Harness.Proofs.ServiceDecodeQuoteBits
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

def lowerBytes (n : Nat) : Bytes :=
  if n < 128 then [UInt8.ofNat n] else
    [UInt8.ofNat (if n < 2048 then n/64+192 else n/64%64+128), UInt8.ofNat (n%64+128)]

def restBytes (n : Nat) : Bytes :=
  if n < 2048 then lowerBytes n else
    UInt8.ofNat (if n < 65536 then n/4096+224 else n/4096%64+128) :: lowerBytes n

omit [Bindings] in
theorem encodedBytes (n : Nat) :
    encodeScalar n = if n < 65536 then restBytes n
      else UInt8.ofNat (n/262144+240) :: restBytes n := by
  unfold encodeScalar restBytes lowerBytes
  by_cases a : n < 128
  · rw [ite_eq_left (by omega),ite_eq_left (by omega),ite_eq_left (by omega),ite_eq_left a]
  by_cases b : n < 2048
  · simp only [ite_eq_right (by omega : ¬n ≤ 127),ite_eq_left (by omega : n ≤ 2047),
      ite_eq_left (by omega : n < 65536),ite_eq_left b,ite_eq_right a]
  by_cases c : n < 65536
  · simp only [ite_eq_right (by omega : ¬n ≤ 127),ite_eq_right (by omega : ¬n ≤ 2047),
      ite_eq_left (by omega : n ≤ 65535),ite_eq_left c,ite_eq_right b,ite_eq_right a]
  · simp only [ite_eq_right (by omega : ¬n ≤ 127),ite_eq_right (by omega : ¬n ≤ 2047),
      ite_eq_right (by omega : ¬n ≤ 65535),ite_eq_right c,ite_eq_right b,ite_eq_right a]

variable [Separate σ] [StackModel σ]

end JobChannel.HTTPS.Agent.ServiceElf.Decode
