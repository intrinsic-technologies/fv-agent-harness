import Harness.Proofs.ServiceHttpPending

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops

def badCount (n : BitVec 32) := n.toNat = 0 ∨ 16384 < n.toNat

instance (n : BitVec 32) : Decidable (badCount n) := by unfold badCount; infer_instance

theorem refillTest (x : BitVec 32) :
    (x - 0x4001).toNat < 0xffffc000 ↔ badCount x := by
  rw [BitVec.toNat_sub,show (0x4001 : BitVec 32).toNat = 16385 by rfl]
  have := x.isLt
  unfold badCount
  omega

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] [StackModel σ] {s t u : X86.State σ} {xs : Bytes}
    {n : Nat} {ra bp : Word} {c : UInt8}

end JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu
