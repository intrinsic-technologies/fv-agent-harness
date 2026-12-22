import Harness.Proofs.ServiceDecodeQuoteReturn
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

structure QuoteLoop (s t : X86.State σ) (i k : Nat) (xs out : Bytes) : Prop
    extends Scanning s t 0x4105 i k xs out where
  addr : gpr t 0 = rawAt k
  stopAt : gpr t 1 = rawAt (k + xs.length)
  more : xs ≠ []

inductive QuoteNext (s : X86.State σ) (i k : Nat) (xs out : Bytes) : Prop where
  | loop {t : X86.State σ} (p : QuoteLoop s t i k xs out)
  | endInput (done : QuoteExit s i k none) (empty : xs = [])

variable [Separate σ] [StackModel σ]

end JobChannel.HTTPS.Agent.ServiceElf.Decode
