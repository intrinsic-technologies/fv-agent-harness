import Harness.Proofs.ServiceHttpLinePut

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Secure (Point Environment Mixed MbedTlsContract globalEnd)
open ServiceElf.Ops

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t u : X86.State σ} {xs ys pre : Bytes} {vs : List Word}
    {i j n k : Nat} {c : UInt8} {byte : Option UInt8} {env : Environment σ}
    {bs ds : List Bytes}

structure Reader (env : Environment σ) : Prop where
  tls : MbedTlsContract.Read env
  clock : Secure.ClockSource env

structure LineState (s : X86.State σ) (i : Nat) (pre xs : Bytes) (k : Nat) : Prop where
  point : Point s i 14 []
  space : LineSpace s
  slot : LineSlot s pre
  clean : 0 ∉ pre
  ahead : ReadAhead s xs
  count : metaCount s = k
  limit : k ≤ 65536
  zero : gpr s 3 = 0

variable [StackModel σ] [Separate σ]

end JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu
