import Harness.Proofs.ServiceHistoryTextRange

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.History.Text
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Controller.UTF8
open JobChannel.Controller (word word32 octet_wide natWord32 widen32 shrink32)

variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u o : X86.State σ} {x y : UInt8} {bs rest : Bytes} {i j : Nat}

def cont (z : UInt8) : Bool := decide (128 ≤ z.toNat ∧ z.toNat < 192)

omit [Bindings] in
theorem cont_test : ∀ z : UInt8, ((z.toBitVec &&& 0xc0) == 0x80) = cont z := by
  decide +kernel

variable [DataModel σ]

end JobChannel.HTTPS.Agent.ServiceElf.History.Text
