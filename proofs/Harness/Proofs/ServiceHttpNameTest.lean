import Harness.Proofs.ServiceHttpLocals

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops

def nameAlpha (x : UInt8) :=
  (97 ≤ lower x && lower x ≤ 122) || (48 ≤ x && x ≤ 57)

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t u : X86.State σ} {x : UInt8} {i : Nat}

def nameAddr (s : X86.State σ) := gpr s 15 + (gpr s 2 <<< (0 : Nat)) + 0

variable [StackModel σ]

end JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu
