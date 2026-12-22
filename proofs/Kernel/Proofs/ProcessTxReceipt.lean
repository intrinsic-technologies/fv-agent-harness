import Kernel.Proofs.ProcessTxSchedule
import Kernel.Proofs.ProcessSwitchReady

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Clean
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Direct.NetRun.DenialVisit
open Direct.ProcessSwitch (AnswerReturns NoDoorbell Waiting)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 750000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {j l : Nat}

theorem receipt (boot : Booted pin w e b) (tail : AnswerReturns w e sig b)
    (cov : Kernel.Spec.Execution.CoveredPrefix e sig b l)
    (next : ProcessView.Next (Kernel.Spec.Execution.traceWith e sig b) 0 j l)
    (call : ProcessView.Call pin (Kernel.Spec.Execution.traceWith e sig b) 0 j)
    (nr : ProcessView.nr (Kernel.Spec.Execution.traceWith e sig b) j = 34) :
    ∃ m, j < m ∧ m ≤ l ∧ NoDoorbell e sig b m l ∧
      Decision e sig b j m (traceWith e sig b m) (regRax (traceWith e sig b l).cpu) := by
  have sim := ProcessBoundary.replay (sig := sig) boot
  obtain ⟨entry,n,ip,issued⟩ := ProcessBoundary.issued boot (cov.mono next.order) call
  have src : PhysicalEntry ServiceVisits w e sig b j 0 :=
    ⟨entry.start,entry.src,entry.tr,entry.log,entry.here,entry.before,entry.balance,
      entry.calibrated,entry.pid,⟨entry.prior.1,entry.prior.2.1⟩,
      ⟨entry.current.1,entry.current.2.1⟩⟩
  have queue := entry.prior.2.2 (.inl entry.src.user.cpu.ready.slot.user.cpl)
  have o := issued.start.origin
  have svc := (o.roles.active_service o.entered.2.1 o.runnable o.current).1
  have user := next.stop.1
  rw [sim.state cov] at user
  unfold ProcessView.nr at nr
  rw [sim.state (cov.mono (Nat.le_of_lt next.order))] at nr
  have num : regRax (traceWith e sig b j).cpu = 34 := BitVec.eq_of_toNat_eq (by simpa using nr)
  obtain ⟨m,x,r,lo,hi,actual,sa,ready,decision⟩ :=
    scheduled src issued svc num queue next.order user
  have wait := Waiting.answerReady (t := m) issued.start sa ready (by rw [actual]; exact .refl _)
  obtain ⟨c,done,_,_,quiet⟩ := tail wait ready lo hi cov next
  have value : regRax (traceWith e sig b l).cpu = r := by
    rw [done.actual]
    exact done.regs 0 (by decide)
  refine ⟨m,lo,hi,quiet,?_⟩
  rw [actual,value]
  exact decision

end Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Clean
