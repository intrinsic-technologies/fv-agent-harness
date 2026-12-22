import Harness.Proofs.ServiceMainCalls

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

def low (s : X86.State σ) (r : Reg) := (gpr s r).setWidth 8

def flagByte (f : Bool) : BitVec 8 := if f then 1 else 0

def disabled (s : X86.State σ) := (dword s 15 == 0) || (gpr s 0 == 0)

end JobChannel.HTTPS.Agent.ServiceElf.Code
