import Harness.Proofs.ProcessTransportCursorWalk
import Harness.Proofs.Broker.SlotModel
import Harness.Proofs.Window.Shape

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Startup
open X86 X86.Machine X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {h : Window.Home} {pages : Window.Present} {s : Virtual.Cpu h pages}
    {a : BitVec 64} {n : Nat}

theorem OperandBytes.span (ok : OperandBytes s a n) : Window.Span pages a.toNat n := by
  intro j lt
  have mem := ok.present j lt
  let v := a + BitVec.ofNat 64 j
  have room : memoryLimit (Virtual.Slot h pages) + 2^32 ≤ 2^64 := MemoryLayout.limit_room
  have low := ok.low
  have eq : v.toNat = a.toNat + j := by
    unfold v
    rw [BitVec.toNat_add_of_lt] <;> simp only [BitVec.toNat_ofNat] <;> omega
  rw [← eq]
  cases addr : (Window.view h pages).vaToPa v with
  | none =>
    change (PhysicalMemory.read s.external v).isSome at mem
    simp [PhysicalMemory.read,addr] at mem
  | some pa => exact (Window.translates.mp addr).1

end JobChannel.HTTPS.Agent.ServiceElf.Transport
