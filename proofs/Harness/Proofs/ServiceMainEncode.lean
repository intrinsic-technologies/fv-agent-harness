import Harness.Proofs.ServiceMainTurn
import Harness.Proofs.ServiceMainStores
import Harness.Proofs.Broker.DigitPosition

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

namespace JobChannel.HTTPS.Agent.ServiceElf.Code
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate
open JobChannel.CoreTransfer hiding Path
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops
open ServiceElf.Http.Cpu
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u origin : X86.State σ} {i j : Nat}
open Launch.Machine (textEnd)
variable [DataModel σ] [Separate σ] {k : Nat} {x : Word}

namespace Reply

structure Loop (origin s : X86.State σ) (x : Word) (k : Nat) : Prop where
  here : At s (if k < 4 then 0x4b20 else 0x4b34)
  shift : gpr s 1 = shiftWord k
  addr : gpr s 0 = bump x k
  keep : Keep origin s [0,1,2]

end Reply
end JobChannel.HTTPS.Agent.ServiceElf.Code
