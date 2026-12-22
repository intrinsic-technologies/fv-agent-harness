import Harness.Proofs.ServiceDecodeDocMember
import Harness.Proofs.ServiceDecodeDecimal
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
open _root_.JobChannel.Harness.Tools (ws whitespace)
variable {b z : UInt8} {tail left rest : Bytes} {bits : Nat} {y : Word}

namespace Doc.Member

structure Slots (s : X86.State σ) (m : σ) (n : Nat) : Prop where
  model : memLoad m (frameAt s 56) 64 = modelBase
  out : memLoad m (frameAt s 120) 64 = batchBase
  count : memLoad m (frameAt s 104) 64 = BitVec.ofNat 64 n
  base : memLoad m (frameAt s 112) 64 = rawBase

end Doc.Member
end JobChannel.HTTPS.Agent.ServiceElf.Decode
