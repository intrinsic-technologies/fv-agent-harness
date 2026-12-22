import Harness.Proofs.ProcessTransportChecksum
import Harness.Proofs.ProcessTransportPlaced
import Harness.Proofs.Broker.HeaderCall

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu JobChannel.Network.Fixture JobChannel.Network.TCP

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t : X86.State σ}
    {x y : Word} {i : Nat} {part rest pseudo : Bytes}

theorem insertChecksum [Separate σ] (before : Resident s.external x (part ++ [0,0] ++ rest))
    (addr : y = bump x part.length) (bound : x.toNat + part.length + 2 + rest.length < 2^64)
    (w : PutBlock s t i y (checksumReg (pseudo ++ (part ++ [0,0] ++ rest)))) :
    Resident t.external x (JobChannel.Network.TCP.insert pseudo part rest) := by
  have pos : y.toNat = x.toNat + part.length := by
    rw [addr,bump,BitVec.toNat_add_of_lt] <;> simp only [BitVec.toNat_ofNat] <;> omega
  have endAt : (bump y 2).toNat = y.toNat + 2 := by
    rw [bump,BitVec.toNat_add_of_lt] <;> simp only [BitVec.toNat_ofNat] <;> omega
  have first := w.change.resident before.head.head (by omega) (Nat.le_of_lt y.isLt)
  have mid := checksumBytes w
  rw [← List.append_assoc pseudo,← List.append_assoc pseudo] at mid
  have suffix : Resident s.external (bump y 2) rest := by
    have tail := before.tail
    rw [List.length_append,show ([0,0] : Bytes).length = 2 by rfl,bump_add,← addr] at tail
    exact tail
  have last := w.change.higher suffix (by change y.toNat + 2 ≤ _; omega) (by omega)
  unfold JobChannel.Network.TCP.insert
  apply Resident.append
  · apply first.append
    rw [← addr]
    exact mid
  · rw [List.length_append,checksum_size,bump_add,← addr]
    exact last

end JobChannel.HTTPS.Agent.ServiceElf.Transport
