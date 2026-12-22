import Harness.Proofs.ProcessDisclosureHandler
import Kernel.Proofs.ProcessPipeFreshReceipt
import Kernel.Proofs.ProcessSwitchWakeVisit
import Harness.Proofs.ProcessPinned

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 950000
set_option backward.isDefEq.lazyWhnfCore true
namespace Harness.Proofs.ProcessDisclosure.Capture
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees
open Kernel.Proofs.Direct
open Kernel.Proofs.Direct.SlotModel.Schedule (roundSlot)
open Kernel.Proofs.Direct.SlotModel.SysTransition (procWord)
open Kernel.Proofs.KernelObjects.Dispatch (kBlock)
open Harness.Spec.Headline.ResultIO
open JobChannel.HTTPS.Agent

variable {r : KernelRun} {e : Event} {ip result : Addr} {v m : Nat} {x y z : PlatformState}

theorem Delivered.fresh (returns : ProcessSwitch.AnswerReturns r.world r.env r.signals r.initial)
    (wait : ProcessSwitch.Waiting r.world r.env r.signals r.initial e.issue 1 ip
      (r.state v).cpu.GPR[0] 1 v x)
    (ready : RunGuardCold.AnswerReady r.world r.env r.signals r.initial
      (Assembly.Slice.UserResources r.world) 1 (r.state v).cpu.GPR[0] m x)
    (before : e.issue < v) (saved : v < m) (bound : m ≤ e.resume)
    (cov : r.Covered e.resume) (next : ProcessView.Next r.state 1 e.issue e.resume)
    (unblocked : (r.state v).cpu.GPR[0] ≠ kBlock) : Delivered r e v := by
  have answer := ProcessPipeCall.freshAttemptReturn (r := v) returns wait ready
    (Nat.lt_trans before saved) saved bound cov next
  exact ⟨answer.post,answer.retained,unblocked⟩

theorem Delivered.wake (before : e.issue < v) (lo : v < e.resume)
    (atV : Kernel.Proofs.Checked.Execution.traceWith r.env r.signals r.initial v = y)
    (notBlock : y.cpu.GPR[0] ≠ kBlock)
    (land : ProcessSwitch.Returned r.world r.env r.signals r.initial e.issue 1 ip
      y.cpu.GPR[0] e.resume z)
    (frames : ProcessSwitch.Frames 1 y z) : Delivered r e v := by
  have boot : Booted pin r.world r.env r.initial := by rw [pin_eq_pinned]; exact r.boot
  have sim := ProcessBoundary.replay (sig := r.signals) boot
  have cov := sim.covered.mpr land.covered
  have ret : r.state e.resume = z := (sim.state cov).trans land.actual
  have atV' : r.state v = y := (sim.state (cov.mono (Nat.le_of_lt lo))).trans atV
  have ax : (r.state e.resume).cpu.GPR[0] = y.cpu.GPR[0] :=
    (land.registers sim (Nat.lt_trans before lo)).2.1
  unfold Delivered
  rw [atV']
  refine ⟨?_,ax,notBlock⟩
  rw [ret]
  exact frames.reads 1

end Harness.Proofs.ProcessDisclosure.Capture
