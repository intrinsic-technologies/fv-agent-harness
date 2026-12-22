import Kernel.Proofs.ClockCall.Dispatch
import Kernel.Proofs.ClockCall.Result
import Kernel.Proofs.ProcessSwitchReplies
import Kernel.Proofs.ProcessSwitchWords

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ClockCall
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open SlotModel.ProcessClock (ClockReceipt)
open ProcessSwitch (AnswerReturns Waiting)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 580000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {i : Fin 16} {j l : Nat}

theorem returned (tail : AnswerReturns w e sig b) (boot : Booted pin w e b)
    (cov : Kernel.Spec.Execution.CoveredPrefix e sig b l)
    (call : ProcessView.Call pin (Kernel.Spec.Execution.traceWith e sig b) i j)
    (next : ProcessView.Next (Kernel.Spec.Execution.traceWith e sig b) i j l)
    (nr : ProcessView.nr (Kernel.Spec.Execution.traceWith e sig b) j = 32) :
    ∃ q ≤ l, ∃ m, ClockReceipt e sig b j m q i (traceWith e sig b l).cpu.external
      (regRax (traceWith e sig b l).cpu) ∧ NetRun.Calibration.BootReading e sig b m := by
  have sim := ProcessBoundary.replay (sig := sig) boot
  have lt := next.order
  obtain ⟨entry,n,ip,issue⟩ := ProcessBoundary.issued boot (cov.mono lt) call
  have visit := ProcessSwitch.handlerEntry entry
  unfold ProcessView.nr at nr
  rw [sim.state (cov.mono (Nat.le_of_lt lt))] at nr
  have num : regRax (traceWith e sig b j).cpu = 32 := BitVec.eq_of_toNat_eq nr
  obtain ⟨_,plan⟩ := SlotModel.ClockRow.receiptPlan visit issue num
  have physical := SlotModel.ClockRow.liftCall visit issue num plan
  have user := next.stop.1
  rw [sim.state cov] at user
  obtain ⟨q,d,lo,hi,_,actual,m,r,answer,ready,receipt,reading⟩ :=
    ProcessSwitch.byUser physical (fun tick => tick.priv) rfl entry.here.covered lt user
  have frame : Frame (UserState.Reads i) (traceWith e sig b q).cpu.external d.cpu.external := by
    rw [actual]
    exact Frame.refl _
  have waiting := Waiting.ofWords (t := q) issue.start answer.answer.words ready frame (by omega) hi cov next
  obtain ⟨c,done,reads,_⟩ := tail waiting ready (by omega) hi cov next
  rw [actual] at reads
  have kept := receipt.frame (answer.selected.image.slots i)
    (v := c.cpu.external) ⟨UserState.slot_frame reads,fun p hp => reads p (.inl hp)⟩
  have ax : regRax c.cpu = r := done.regs 0 (by decide)
  refine ⟨q,hi,m,?_,reading⟩
  rw [done.actual,ax]
  exact kept

end Kernel.Proofs.Direct.ClockCall
