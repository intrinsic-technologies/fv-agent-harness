import Harness.Proofs.ServiceHttpTrimLength

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t u : X86.State σ} {x : Word} {xs name : Bytes} {j n : Nat} {b : UInt8}

def tailAddr (s : X86.State σ) := gpr s 13 + (gpr s 0 <<< (0 : Nat)) + (-2#64)

omit [DataModel σ] trans event [MemoryModel σ] [Bindings] in
theorem tailAddress (prev : gpr s 13+1 = gpr s 12) (idx : (gpr s 0).toNat = n+3) :
    tailAddr s = bump (gpr s 12) n := by
  have val : gpr s 0 = BitVec.ofNat 64 (n+3) := by rw [← idx,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  rw [tailAddr,BitVec.shiftLeft_zero,val,BitVec.ofNat_add,BitVec.add_assoc,BitVec.add_assoc]
  change gpr s 13 + (BitVec.ofNat 64 n + 1) = _
  rw [BitVec.add_comm _ (1 : Word),← BitVec.add_assoc,prev]; rfl

end JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu
