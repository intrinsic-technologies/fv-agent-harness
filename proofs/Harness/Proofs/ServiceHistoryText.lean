import Harness.Proofs.ServiceHistoryTextScalar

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

open _root_.JobChannel.Harness Ulib
open ToolsArgs (LibLayout libSpill)
variable [DataModel σ] [StackModel σ]

def after (s : X86.State σ) (bs : Bytes) : σ :=
  if bs = [] then s.external else libSpill s

variable [Separate σ]

end JobChannel.HTTPS.Agent.ServiceElf.History.Text
