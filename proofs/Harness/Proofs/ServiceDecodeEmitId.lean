import Harness.Proofs.ServiceDecodeEmitTag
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

variable [Separate σ] {n l : Nat} {ix : Word} {b : UInt8}

omit [Separate σ] [Bindings] [PhysicalMemory σ] translation events [MemoryModel σ] [DataModel σ] in
theorem idSizeAddr : recordAt s i 4 + 8 = recordAt s i 12 := by
  rw [recordAt,BitVec.add_assoc]; rfl

omit [Separate σ] [Bindings] in
theorem twoBytes : outPtr (bs ++ [b,n.toUInt8]) = outPtr bs + 2 := by
  rw [out_append]; rfl

end JobChannel.HTTPS.Agent.ServiceElf.Decode
