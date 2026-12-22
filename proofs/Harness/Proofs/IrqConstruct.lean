import Harness.Proofs.IrqProjection
import Harness.Proofs.IrqCoreClock

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 16384
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.Low.Irq

variable {r : JobChannel.HTTPS.Agent.KernelRun}

def timeline {start : Nat} (c : IrqClock r start) : Timeline r :=
  ⟨c.cut,c.hit,c.burst,c.succ⟩

def Compatible {start : Nat} (c : IrqClock r start) := (timeline c).Local

noncomputable def ofFinite (o : ScheduledKernel r) (finite : FiniteNmiBursts r)
    (start : Nat) (ok : Compatible (IrqClock.ofFinite o finite start)) : View :=
  (timeline (IrqClock.ofFinite o finite start)).view o ok

end JobChannel.HTTPS.Agent.Low.Irq
