import Harness.Proofs.ServiceHttpResponseReturn

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops
open Secure (globalEnd)

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] [StackModel σ] {s t u : X86.State σ} {w : Word}

structure ResponseStack (s t : X86.State σ) (ra : Word) : Prop where
  walk : Walk s t
  here : At t 0x1beb
  frame : floor ≤ (stackPtr t + 56).toNat ∧ Upper t (stackPtr t + 56) (slots s ra)
  rsp : stackPtr t + 56 + 48 = stackPtr s
  distance : (stackPtr t + 56).toNat + 48 = (stackPtr s).toNat
  aligned : gpr t 5 = stackPtr t + 96
  args : Keep s t [4,5]
  delta : Binary.Change s t ((stackPtr t + 56).toNat) (stackPtr s).toNat

structure ResponseLeft (root s u : X86.State σ) (ra : Word) : Prop where
  walk : Walk s u
  target : u.RIP = ra
  ready : ReadyToStep u
  same : u.external = s.external
  rsp : stackPtr u = stackPtr root + 8
  saved : Kept root u
  result : gpr u 0 = (dword s 13).setWidth 64

variable {root : X86.State σ}

end JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu
