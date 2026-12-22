import Harness.Proofs.ServiceElfOpsMain
import Harness.Proofs.ServiceHttpCpu
import Harness.Proofs.ServiceLaunchFrame
import Harness.Proofs.ServiceSecureTrace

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
open Launch.Machine (Frame pushFrameStep)
open Secure
variable [DataModel σ]

def aligned (s : X86.State σ) : Word := stackPtr s &&& 0xfffffffffffffff0

end JobChannel.HTTPS.Agent.ServiceElf.Code
