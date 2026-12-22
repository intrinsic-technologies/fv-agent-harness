import Harness.Spec.Channel.Harness.AtomicBlocks

set_option autoImplicit false
set_option maxHeartbeats 500000
namespace JobChannel.Harness.Traffic.Atomic
open Isolation

structure Vacant (r : Ring) : Prop where
  bounded : r.Bounded
  used : r.used = 0
  reader : r.reader = true
  writer : r.writer = true

theorem vacant : Vacant Ring.empty := ⟨by unfold Ring.Bounded; decide,rfl,rfl,rfl⟩

def state (r : Ring) (data seen : Bytes) : Traffic.Channel :=
  ⟨Isolation.initial,r,data,seen⟩

variable {b rest seen : Bytes} {r : Ring} {k : Nat}

theorem drained (h : Vacant r) (b : Bytes) : Vacant ((r.store b).discard b.length) := by
  have zero : ((r.store b).discard b.length).used = 0 := by
    simp [Ring.discard,Ring.store,h.used]
  exact ⟨⟨Ring.in_range ..,by rw [zero]; omega⟩,zero,h.reader,h.writer⟩

end JobChannel.Harness.Traffic.Atomic
