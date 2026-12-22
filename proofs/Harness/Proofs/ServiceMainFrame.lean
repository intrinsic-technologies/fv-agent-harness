import Harness.Proofs.ServiceHttpStack
import Harness.Proofs.ServiceElfOpsMain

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
variable [DataModel σ] [StackModel σ] {w : Word}

def locals (s : X86.State σ) : Word := gpr s 5 + (-80#64)

structure MainEntry (s t : X86.State σ) (ra : Word) : Prop where
  walk : Walk s t
  here : At t 0x49a2
  frame : floor ≤ (stackPtr t + 40).toNat ∧ Upper t (stackPtr t + 40) (slots s ra)
  rsp : stackPtr t + 40 + 48 = stackPtr s
  distance : (stackPtr t + 40).toNat + 48 = (stackPtr s).toNat
  aligned : stackPtr t = locals t
  args : Keep s t [4,5]
  delta : Binary.Change s t ((stackPtr t + 40).toNat) (stackPtr s).toNat

structure MainLeft (root s u : X86.State σ) (ra : Word) : Prop where
  walk : Walk s u
  target : u.RIP = ra
  ready : ReadyToStep u
  same : u.external = s.external
  rsp : stackPtr u = stackPtr root + 8
  saved : Kept root u
  result : gpr u 0 = (dword s 13).setWidth 64

variable {root : X86.State σ}

end JobChannel.HTTPS.Agent.ServiceElf.Code
