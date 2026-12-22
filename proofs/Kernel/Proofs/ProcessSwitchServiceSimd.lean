import Kernel.Proofs.ProcessSwitchServiceScalar
import Kernel.Proofs.ServiceNoFileTimeSimd
import Kernel.Proofs.ProcessSwitchRxFp
import Kernel.Proofs.ProcessSwitchTxFp

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSwitch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000
set_option pp.structureInstances false

theorem ImageCuts.serviceSimd {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b : PlatformState} {j l : Nat}
    (cuts : ImageCuts) (boot : Booted pin w e b) (cov : Kernel.Spec.Execution.CoveredPrefix e sig b l)
    (next : ProcessView.Next (Kernel.Spec.Execution.traceWith e sig b) 0 j l)
    (call : ProcessView.Call pin (Kernel.Spec.Execution.traceWith e sig b) 0 j)
    (nr : ProcessView.nr (Kernel.Spec.Execution.traceWith e sig b) j ∈ [0,1,32,33,34,35]) :
    Simd (Kernel.Spec.Execution.traceWith e sig b j) (Kernel.Spec.Execution.traceWith e sig b l) := by
  have lt := next.order
  have sim := ProcessBoundary.replay (sig := sig) boot
  have user := (ProcessBoundary.visit boot cov next.stop).2.user.cpu.ready.slot.user.cpl
  obtain ⟨entry,_,_,issued⟩ := ProcessBoundary.issued boot (cov.mono lt) call
  unfold ProcessView.nr at nr
  rw [sim.state (cov.mono (Nat.le_of_lt lt))] at nr ⊢
  change (regRax (traceWith e sig b j).cpu).toNat ∈ [0,1,32,33,34,35] at nr
  have reach : ∃ m a, j < m ∧ m ≤ l ∧ Approach w e sig b m a ∧
      FpHeld 0 (traceWith e sig b j) a := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at nr
    rcases nr with h | h | h | h | h | h
    · exact serviceScalarApproach entry issued (by omega) lt user
    · exact serviceScalarApproach entry issued (by omega) lt user
    · exact clockApproach entry issued (BitVec.eq_of_toNat_eq h) lt user
    · exact randomApproach entry issued (BitVec.eq_of_toNat_eq h) lt user
    · exact txApproach entry issued (BitVec.eq_of_toNat_eq h) lt user
    · exact rxApproach entry issued (BitVec.eq_of_toNat_eq h) lt user
  obtain ⟨m,a,lo,hi,app,held⟩ := reach
  exact held.complete cuts boot app lo hi cov next

end Kernel.Proofs.Direct.ProcessSwitch
