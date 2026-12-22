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
    {num used len : Nat}

structure ChunkBase (s : X86.State σ) (num : Nat) (pre xs : Bytes) (k : Nat) : Prop where
  out : slot64 s 88 = rawPtr
  zero : slot32 s 64 = 0
  index : (dword s 12).toNat = num
  data : Resident s.external rawPtr pre
  bound : pre.length ≤ bodyMax
  ahead : ReadAhead s xs
  count : metaCount s = k
  limit : k ≤ 65536

structure ChunkTop (s : X86.State σ) (num : Nat) (pre xs : Bytes) (k : Nat) : Prop
    extends ChunkBase s num pre xs k where
  total : (dword s 3).toNat = pre.length

structure ChunkPart (s : X86.State σ) (num used len : Nat) (pre xs : Bytes) (k : Nat) : Prop
    extends ChunkBase s num pre xs k where
  prev : (slot32 s 68).toNat = used
  size : (gpr s 13).toNat = len
  room : used + len ≤ bodyMax

theorem ChunkBase.move (a : ChunkBase s num pre xs k) (q : FrameAt s i)
    (p : Local s t j 0) (idx : gpr t 12 = gpr s 12) : ChunkBase t num pre xs k :=
  ⟨(p.body q).out.trans a.out,(p.body q).size.trans a.zero,
    by rw [dword,idx]; exact a.index,p.raw a.data a.bound,a.bound,p.ahead a.ahead,
    p.count.trans a.count,a.limit⟩

theorem ChunkTop.move (a : ChunkTop s num pre xs k) (q : FrameAt s i)
    (p : Local s t j 0) (idx : gpr t 12 = gpr s 12) (count : gpr t 3 = gpr s 3) :
    ChunkTop t num pre xs k :=
  ⟨a.toChunkBase.move q p idx,by rw [dword,count]; exact a.total⟩

theorem ChunkPart.move (a : ChunkPart s num used len pre xs k) (q : FrameAt s i)
    (p : Local s t j 0) (idx : gpr t 12 = gpr s 12) (size : gpr t 13 = gpr s 13) :
    ChunkPart t num used len pre xs k :=
  ⟨a.toChunkBase.move q p idx,by rw [(p.body q).used]; exact a.prev,
    by rw [size]; exact a.size,a.room⟩

end JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu
