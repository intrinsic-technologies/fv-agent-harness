import Kernel.Proofs.EgressRunCq
import Kernel.Proofs.DmaRun
import Kernel.Proofs.DmaRunBeforeTx
import Kernel.Proofs.DmaRunHistory

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.EgressRun
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Proofs.Checked.Ena
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {k : Nat}

theorem CqHistory.runtime {t : BusCpu} (pre : CqHistory (traceWith e sig b) (obsWith e sig b) k)
    (hb : Booted pin w e b) (step : BusStep e (steppedWith e sig b k) t)
    (read : (traceWith e sig b k).nic.dev.ctrl.readRequest = none)
    (groups : (traceWith e sig b k).nic.dev.ctrl.groups = 0)
    (head : 11 ≤ (traceWith e sig b k).nic.dev.adminHead)
    (events : ∀ x ∈ (obsWith e sig b k).mmioWrites, DmaRun.Door x)
    (pending : DmaRun.TeardownPending (DmaRun.captureStep (traceWith e sig b k).nic.cfg
      (traceWith e sig b k).nic.dev t.external.ram)) :
    CqHistory (traceWith e sig b) (obsWith e sig b) (k+1) := by
  let a := steppedWith e sig b k
  have raised : a.nic = (traceWith e sig b k).nic := (raised_fields _ _).1
  have obs := (next_trace (b₀ := b) (sig := sig) (k := k) step.retire).2.1
  have triggers : ∀ x ∈ barEvents a.nic.cfg t.external.ram, DmaRun.Door x := by
    rw [obs] at events
    exact events
  have keep := DmaRun.prepared_fields (d := a.nic.dev) (e.nicInput a.stepNum)
    (DmaRun.config hb sig k).1 (by rw [raised,read]) (by rw [raised,groups])
    (by rw [raised]; exact head) triggers (by rw [raised]; exact pending)
  exact pre.after hb step (Nat.le_of_eq keep.1.symm) keep.2

omit [Kernel.Proofs.NetworkConfig] in
theorem CqHistory.prior {s : TraceStates} {obs : TraceEvents} (pre : CqHistory s obs k) :
    DmaRun.PriorTx obs k (s k).nic.dev.ctrl.txCompleted := pre.older

end Kernel.Proofs.Direct.EgressRun
