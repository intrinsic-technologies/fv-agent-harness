import Harness.Proofs.Guarantees.ClosureControllerRequests
import Harness.Proofs.Guarantees.KernelClauses
import Harness.Proofs.Guarantees.ScheduledCore
import Harness.Proofs.ProcessPinned
import Kernel.Proofs.ProcessLaunchAssemble
import Kernel.Proofs.ProcessPipeCallHistory
import Kernel.Proofs.ProcessPipeCallPipes
import Kernel.Proofs.ProcessSwitchScalar
import Kernel.Proofs.ProcessUser

namespace Harness.Proofs.Headline

open JobChannel.HTTPS.Agent Kernel.Spec.Guarantees Kernel.Proofs.Direct
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000

theorem pinnedSchedule (visits : ProcessLaunch.FreshVisits) (logs : ProcessPipeCall.Receipts)
    (returns : ProcessSwitch.ScalarReturns) (pipes : ProcessPipeCall.Pipes) : PinnedSchedule := by
  intro r _ _ k n first cov
  have boot : Booted pin r.world r.env r.initial := by
    rw [pin_eq_pinned]
    exact r.boot
  have receipts := pipes boot first cov
  have exits := ProcessSwitch.exit boot first cov
  rw [pin_eq_pinned] at receipts exits
  refine ⟨pinned, first, cov, {
    launch := ProcessLaunch.launch visits boot first cov
    journal := ProcessPipeCall.Receipts.journal logs boot first cov
    root := ?_
    user := ?_
    interrupt := ?_
    scalarReturn := ?_
    pipes := receipts
    exit := exits }⟩
  · intro i j _ le user
    exact ProcessBoundary.root boot (cov.mono le) user
  · intro i j _ lt user
    exact Kernel.Proofs.ProcessUser.userStep pinned.confinement pinned.egress r.boot
      (cov.mono lt) user
  · intro j l _ hi next miss
    have absent : ¬ ProcessView.Call pin r.state 2 j := by
      rw [pin_eq_pinned]
      exact miss
    have resumed := ProcessSwitch.noCall boot (cov.mono hi) next absent
    rw [pin_eq_pinned] at resumed
    exact resumed
  · intro j l _ hi next call _ small
    have issued : ProcessView.Call pin r.state 2 j := by
      rw [pin_eq_pinned]
      exact call
    obtain ⟨regs,simd⟩ := returns boot (cov.mono hi) next issued small
    exact ⟨regs,simd.xmm,simd.mxcsr⟩

theorem closeControllerRequestsAtCuts (visits : ProcessLaunch.FreshVisits) (logs : ProcessPipeCall.Receipts)
    (returns : ProcessSwitch.ScalarReturns) (pipes : ProcessPipeCall.Pipes)
    (coverage : ProcessCore.ControllerSites) (startup : ProcessCore.ControllerStartup)
    (transfers : ProcessCore.ControllerTransfers) (dispatch : ProcessCore.ControllerDispatch) :
    CoreRequestsAtCuts :=
  closeControllerRequestsFromLeaves (pinnedSchedule visits logs returns pipes) visits coverage startup transfers dispatch

end Harness.Proofs.Headline
