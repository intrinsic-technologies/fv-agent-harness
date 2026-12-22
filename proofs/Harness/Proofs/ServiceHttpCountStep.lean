import Harness.Proofs.ServiceHttpBodyByte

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
    {xs pre : Bytes} {bs : List Bytes} {env : Environment σ}
    {ys : Bytes} {c : UInt8} {b : Option UInt8}

structure CountState (s : X86.State σ) (pre : Bytes) (n : Nat) (c : UInt8) (xs : Bytes) : Prop where
  output : slot64 s 88 = rawPtr
  size : slot32 s 64 = BitVec.ofNat 32 (pre.length+1+n)
  count : (gpr s 3).toNat = pre.length+1+n
  idx : (gpr s 1).toNat = pre.length+1
  clear : gpr s 13 = 0
  val : gpr s 0 = readWord (some c)
  bound : pre.length+1+n ≤ bodyMax
  data : Resident s.external rawPtr pre
  ahead : ReadAhead s xs

end JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu
