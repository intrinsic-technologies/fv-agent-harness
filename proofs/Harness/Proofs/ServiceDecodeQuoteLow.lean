import Harness.Proofs.ServiceDecodeQuoteRead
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

def slashIndex (b : UInt8) : Word :=
  ((extByte b + (-34#64)).setWidth 32).setWidth 64

omit [Bindings] in
theorem slashChecks : ∀ b : UInt8,
    (condHolds 14 (cmpSpec ((extByte b).setWidth 32) 101) = decide (b ≤ 101)) ∧
    (condHolds 14 (cmpSpec ((extByte b).setWidth 32) 113) = decide (b ≤ 113)) ∧
    (((slashIndex b).setWidth 32).toNat ≤ 58 ↔ 34 ≤ b ∧ b ≤ 92) ∧
    ((34 ≤ b ∧ b ≤ 92) → escapeMask.getLsbD (bitOffset (slashIndex b)) =
      decide (b = 34 ∨ b = 47 ∨ b = 92)) := by decide

variable [Separate σ] [StackModel σ]

end JobChannel.HTTPS.Agent.ServiceElf.Decode
