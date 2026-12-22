import Harness.Proofs.ServiceHttpLeading

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops
open Secure (globalEnd editEffect)
open ToolsArgs (libSpill CStringAt)

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t u : X86.State σ} {x : Word} {xs name : Bytes} {j n : Nat}

theorem ValueAt.localStep (v : ValueAt s x name xs) (p : Local s t j n) :
    ValueAt t x name xs := by
  have bot := v.low
  have top := v.high
  have cap : afterLine ≤ globalEnd := by decide
  exact ⟨p.string v.nameData (by omega),p.string v.value (by omega),bot,top⟩

end JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu
