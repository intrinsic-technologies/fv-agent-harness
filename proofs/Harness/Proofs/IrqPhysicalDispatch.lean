import Harness.Proofs.IrqReleaseProgress
import Harness.Proofs.IrqCoreFaultRules
import Harness.Proofs.IrqAfterNmi

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 2500000
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent
open X86.Machine Kernel.Spec Kernel.Spec.Platform Harness.Spec.Runtime Kernel.Spec.Execution
open Low Low.Channel
open Low.Sched (M)
variable {r : JobChannel.HTTPS.Agent.KernelRun} {start : Nat}

namespace Low.Irq

structure HardwareInputs (r : JobChannel.HTTPS.Agent.KernelRun) (start : Nat) : Prop where
  cache : NmiCaches r start
  mode : AfterNmi r start

theorem HardwareInputs.no_delivery (none : ∀ j, start ≤ j → ¬ NmiPair r j) :
    HardwareInputs r start :=
  ⟨fun j lo pair => (none j lo pair).elim,fun _ j lo pair => (none j lo pair).elim⟩

end Low.Irq

end JobChannel.HTTPS.Agent
