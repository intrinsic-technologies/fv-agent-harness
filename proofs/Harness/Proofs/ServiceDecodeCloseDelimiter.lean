import Harness.Proofs.ServiceDecodeCloseParent

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000
namespace JobChannel.HTTPS.Agent.ServiceElf.Decode.Doc.Close
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open _root_.JobChannel.Harness
open ToolsArgs (slotSP)
open _root_.JobChannel.Harness.Tools (ws whitespace)
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
  {s t u v : X86.State σ} {m m' : σ} {i j k a n d pc next kind : Nat} {x : Word}
  {xs ys : Bytes} {b : UInt8} {P Q : Nat → Prop} {c : Region}

def byteWord (b : UInt8) := b.toBitVec.setWidth 32

omit [Bindings] in
theorem matchByte (b : UInt8) (ok : kind = 1 ∨ kind = 2) :
    let r := mergeGPR 8 (if (kind == 1) then 1 else 0) 0
    let v := (((r.setWidth 32 <<< (5 : Nat)).setWidth 64).setWidth 32 ||| 93).setWidth 64
    (v.setWidth 32 == byteWord b) = decide (b = delimiter kind) := by
  rcases ok with rfl | rfl <;> revert b <;> decide

variable [Separate σ] [StackModel σ]

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Doc.Close
