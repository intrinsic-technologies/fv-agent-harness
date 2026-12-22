import Kernel.Proofs.ProcessSwitchTableNext
import Kernel.Proofs.ProcessSwitchTableCalls

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSwitch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000
set_option pp.structureInstances false

theorem serviceTables {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b : PlatformState} {j l : Nat} (cuts : ImageCuts) (boot : Booted pin w e b)
    (cov : CoveredPrefix e sig b l) (next : ProcessView.Next (traceWith e sig b) 0 j l)
    (call : ProcessView.Call pin (traceWith e sig b) 0 j)
    (nr : ProcessView.nr (traceWith e sig b) j ∈ [0,1,32,33,34,35]) :
    Frame (c6iMetalLayout.slotTables 0).contains (traceWith e sig b j).cpu.external
      (traceWith e sig b l).cpu.external := by
  have sim := ProcessBoundary.replay (sig := sig) boot
  obtain ⟨entry,n,ip,issued⟩ := ProcessBoundary.issued boot (cov.mono next.order) call
  have atJ := sim.state (cov.mono (Nat.le_of_lt next.order))
  have user := next.stop.1
  rw [sim.state cov] at user
  change (regRax (traceWith e sig b j).cpu).toNat ∈ [0,1,32,33,34,35] at nr
  rw [atJ] at nr
  have start : SlotTable.ToSchedule w e sig b j l := by
    have src := entry.src.user
    have svc : Transport.service KernelLinkMap.pinned (Checked.Execution.traceWith e sig b) j :=
      ⟨(src.system.roles.boot 0 (.inl src.runnable) (by decide)).1,
        src.cpu.ready.slot.active,src.current⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at nr
    rcases nr with rd | wr | clock | random | tx | rx
    · exact SlotTable.scalar entry issued (.inl (BitVec.eq_of_toNat_eq rd)) next.order user
    · exact SlotTable.scalar entry issued (.inr (BitVec.eq_of_toNat_eq wr)) next.order user
    · exact SlotTable.fromClock entry issued (BitVec.eq_of_toNat_eq clock) next.order user
    · exact SlotTable.fromRandom entry issued (BitVec.eq_of_toNat_eq random) next.order user
    · exact SlotTable.fromTx entry issued (BitVec.eq_of_toNat_eq tx) svc next.order user
    exact SlotTable.fromRx entry issued (BitVec.eq_of_toNat_eq rx) svc next.order user
  obtain ⟨k,x,lo,hi,held,app⟩ := start
  rw [atJ]
  exact SlotTable.complete held cuts boot app lo hi cov next

end Kernel.Proofs.Direct.ProcessSwitch
