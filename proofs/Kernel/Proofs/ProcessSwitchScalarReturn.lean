import Kernel.Proofs.ProcessSwitchAll
import Kernel.Proofs.ProcessSwitchReadFp
import Kernel.Proofs.ProcessSwitchWriteFp
import Kernel.Proofs.ProcessSwitchReplyFp
import Kernel.Proofs.ProcessSwitchScheduleFp

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSwitch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits VisitInvariant)
open Assembly.Slice (RetryNumber)
open SlotModel.SysTransition (IssuedCall)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000
set_option pp.structureInstances false

private theorem scalarApproach {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b : PlatformState} {j n l : Nat} {ip : Addr}
    (entry : PhysicalEntry LiveQueueVisits w e sig b j 2)
    (call : IssuedCall w e sig b j 2 n ip)
    (nr : (regRax (traceWith e sig b j).cpu).toNat < 2)
    (lt : j < l) (user : (traceWith e sig b l).cpu.CPL = 3) :
    ∃ m a, j < m ∧ m ≤ l ∧ Approach w e sig b m a ∧ FpHeld 2 (traceWith e sig b j) a := by
  have physical : PhysicalEntry VisitInvariant w e sig b j 2 :=
    (LiveReplay.Checked.Kernel.Proofs.Direct.NetRun.DenialVisit.PhysicalEntry.serviceEntry
      entry).backedVisit.forgetBacking
  have cases : (regRax (traceWith e sig b j).cpu).toNat = 0 ∨
      (regRax (traceWith e sig b j).cpu).toNat = 1 := by omega
  rcases cases with read | write
  · have rd : regRax (traceWith e sig b j).cpu = 0 := BitVec.eq_of_toNat_eq read
    obtain ⟨_,pos,plan⟩ := RunGuardCold.Fresh.VisitRead.readRepliedFp physical call rd
    exact repliedFp entry call (by rw [rd]; unfold RetryNumber; decide) pos plan lt user
  have wr : regRax (traceWith e sig b j).cpu = 1 := BitVec.eq_of_toNat_eq write
  obtain ⟨_,pos,plan⟩ := RunGuardCold.Fresh.VisitWrite.writeRepliedFp physical call wr
  exact repliedFp entry call (by rw [wr]; unfold RetryNumber; decide) pos plan lt user

theorem ImageCuts.scalarReturns (cuts : ImageCuts) : ScalarReturns := by
  intro w e sig b j l boot cov next call nr
  refine ⟨?_,?_⟩
  · rcases registerCases boot cov next call with ok | exec
    · exact ok.1
    exact False.elim ((by decide : ¬ (23 : Nat) < 2) (exec.1 ▸ nr))
  have lt := next.order
  have sim := ProcessBoundary.replay (sig := sig) boot
  have user := (ProcessBoundary.visit boot cov next.stop).2.user.cpu.ready.slot.user.cpl
  obtain ⟨entry,_,_,issued⟩ := ProcessBoundary.issued boot (cov.mono lt) call
  unfold ProcessView.nr at nr
  rw [sim.state (cov.mono (Nat.le_of_lt lt))] at nr ⊢
  obtain ⟨m,a,lo,hi,app,held⟩ := scalarApproach entry issued nr lt user
  exact held.complete cuts boot app lo hi cov next

end Kernel.Proofs.Direct.ProcessSwitch
