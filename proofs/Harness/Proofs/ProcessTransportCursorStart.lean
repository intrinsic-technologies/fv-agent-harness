import Harness.Proofs.ProcessTransportCursorAccess
import Harness.Proofs.ServiceStepsLoads

set_option autoImplicit false
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport

open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.CoreTransfer
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {s : Slot.CPU}

theorem NetRange.area {x : Word} {n : Nat} (h : NetRange x n) : Slot.Area x n := by
  unfold NetRange at h
  exact .inl (by omega)

theorem splitSlotAccess {x : Word} {n i k : Nat} (w : DataWritable s x n)
    (le : i+k ≤ n) : DataReadable s (bump x i) k ∧ DataWritable s (bump x i) k := by
  have used : JobChannel.Startup.Virtual.Usable s.external x n := w.mem
  have addr := JobChannel.Startup.Window.advanced used.1 (k := i) (by omega)
  apply JobChannel.Broker.Linked.Binary.Slot3.perms
  · constructor
    · rw [addr]
      intro a lt
      rw [Nat.add_assoc]
      exact used.1 _ (by omega)
    · intro a lt
      change (PhysicalMemory.read s.external (bump (bump x i) a)).isSome
      rw [← bump_add]
      exact used.2 (i+a) (by omega)
  · rw [addr,Nat.add_assoc]
    exact Nat.le_trans (Nat.add_le_add_left le _) w.low

theorem GlobalAccess.backed (live : Slot.Backed s.external.ram) : GlobalAccess s :=
  ⟨fun ok => (live.perms ok.area).1,fun ok => (live.perms ok.area).2,
    fun ok => live.ok ok.area.span,
    fun ok => (live.perms (.inl (by omega))).1,splitSlotAccess⟩

theorem SocketAt.initial (loads : Slot.Loads s.external.ram) : SocketAt s {} := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · change memLoad s.external Global.net_stats 64 = 0
    exact loads.blank (by decide) (by decide) (by decide)
  · change memLoad s.external Global.state 32 = 0
    exact loads.blank (by decide) (by decide) (by decide)
  · exact fun h => False.elim (h rfl)
  · exact fun h => False.elim (h rfl)
  · intro h
    cases h <;> contradiction
  · intro h
    contradiction

end JobChannel.HTTPS.Agent.ServiceElf.Transport
