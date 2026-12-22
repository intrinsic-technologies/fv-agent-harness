import Harness.Proofs.ServiceHttpChunkState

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
    {num used len pos : Nat}

structure ChunkIndex (s : X86.State σ) (used len pos : Nat) : Prop where
  base : gpr s 14 = bump rawPtr used
  last : (gpr s 15).toNat+1 = len
  idx : (gpr s 3).toNat = pos

structure ChunkByte (s : X86.State σ) (num used len pos : Nat) (pre xs : Bytes) (k : Nat)
    (c : UInt8) : Prop where
  part : ChunkPart s num used len pre xs k
  cursor : ChunkIndex s used len pos
  byte : gpr s 0 = readWord (some c)
  prefixLen : pre.length = used+pos

end JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu
