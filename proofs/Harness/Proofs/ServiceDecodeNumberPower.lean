import Harness.Proofs.ServiceDecodeNumberSign

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000
namespace JobChannel.HTTPS.Agent.ServiceElf.Decode.Number
open _root_.JobChannel.Harness
open Provider (digitByte)
variable {xs ys zs ds : Bytes} {n k : Nat} {neg nz frac : Bool} {c : UInt8}
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open ToolsArgs (slotSP)
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
  {s t u v w : X86.State σ} {i j pc next a stop : Nat} {b : UInt8} {z : Word}
variable [Separate σ] [StackModel σ]

def flag (x : Bool) : BitVec 8 := if x then 1 else 0

structure PlainInfo (u : X86.State σ) (neg nz : Bool) (n : Nat) : Prop where
  count : (dword u 6).toNat = n
  minus : octet u 2 = flag neg
  nonzero : octet u 8 = flag nz

omit [Bindings] in
theorem testE (b : UInt8) :
    let x := ((b.toBitVec.setWidth 32).setWidth 64).setWidth 32
    ((((x ||| 0x20).setWidth 64).setWidth 32) == 101) = decide (b = 69 ∨ b = 101) := by
  revert b
  decide

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Number
