import Harness.Proofs.ServiceHttpSeparate

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops
open ToolsArgs (CStringAt)
open Ulib (cByte)

abbrev zx (x : UInt8) := x.toBitVec.setWidth 32

theorem zxSpace : ∀ x : UInt8, ((zx x == 9) || (zx x == 32)) = space x := by decide

theorem zxWord (x : UInt8) : (x.toBitVec.setWidth 64).setWidth 32 = zx x := by
  rw [BitVec.setWidth_setWidth_of_le _ (by decide)]

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t u : X86.State σ} {x : UInt8} {xs name : Bytes}

end JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu
