import Kernel.Proofs.BlockedOriginHistory
import Kernel.Proofs.ProcessBoundary

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.PipeRetry
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.ProcessView hiding Frame
open RunGuardCold ProcessSwitch
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 450000

theorem Sleepers.atIssue
    {w e sig b u ret idle first n flag d x t a j}
    (hist : Sleepers w e sig b d x)
    (h : ParkHandler w e sig b u ret idle first n flag d x t a)
    (small : (SlotModel.SysTransition.procWord (SlotModel.Schedule.roundSlot first n)
      x.cpu.external 14).toNat < 4)
    (jd : j < d)
    (start : User (traceWith e sig b) j (SlotModel.Schedule.roundSlot first n))
    (away : Away (traceWith e sig b) (SlotModel.Schedule.roundSlot first n) j t) :
    ∃ ip, Sleeping w e sig b (SlotModel.Schedule.roundSlot first n) j ip d x := by
  obtain ⟨r,ip,old⟩ := hist _ ⟨h.entry.blocked,small⟩
  have prior := old.before
  have later := h.elapsed
  have sim := ProcessBoundary.replay (sig := sig) h.facts.boot
  have cov := sim.covered.mpr h.facts.covered
  rcases Nat.lt_trichotomy j r with lt | eq | gt
  · have firstUser := old.saved.issue.origin.entered
    apply False.elim
    apply away r lt (by omega)
    unfold User
    rw [sim.state (cov.mono (by omega : r ≤ t))]
    exact ⟨firstUser.1,firstUser.2.1⟩
  · subst j
    exact ⟨ip,old⟩
  apply False.elim
  apply old.away j gt jd
  unfold User at start
  rw [sim.state (cov.mono (by omega : j ≤ t))] at start
  exact start

end Kernel.Proofs.Direct.PipeRetry
