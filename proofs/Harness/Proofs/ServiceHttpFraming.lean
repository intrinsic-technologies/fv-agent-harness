import Harness.Proofs.ServiceHttpHeaders

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops
open Secure (Environment)

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t u : X86.State σ} {n k i j : Nat} {h : Fields}
    {xs : Bytes} {env : Environment σ}

def bodyStart : Mode → Nat
  | .counted _ => 0x2176
  | .chunked => 0x209f

structure BodyStart (s : X86.State σ) (m : Mode) (xs : Bytes) (k : Nat) : Prop where
  output : slot64 s 88 = rawPtr
  length : slot64 s 64 = payloadLength (some m)
  valid : ∀ n, m = .counted n → 0 < n ∧ n ≤ bodyMax
  ahead : ReadAhead s xs
  counter : metaCount s = k
  bound : k ≤ 65536

end JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu
