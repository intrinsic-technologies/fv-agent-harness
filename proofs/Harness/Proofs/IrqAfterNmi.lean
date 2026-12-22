import Harness.Proofs.IrqPhysicalReady
import Harness.Proofs.IrqErasedView
import Harness.Proofs.IrqInputAlignment
import Harness.Proofs.IrqCsRefresh
import Harness.Proofs.IrqFiniteSimulation
import Harness.Proofs.IrqMaskedPrefix
import Lean
import Kernel.Spec.Platform
import Init.Data.String.Lemmas.Pattern.TakeDrop.String
import Harness.Proofs.IrqVmxRules

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 16384
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.Low.Irq
open X86 X86.Machine X86.Helpers X86Proofs Kernel.Spec Kernel.Spec.Layout
open Kernel.Spec.Platform Harness.Spec.Runtime Kernel.Spec.Execution
open JobChannel.HTTPS.Agent.Device IrqTransport

variable {r : JobChannel.HTTPS.Agent.KernelRun} {start i : Nat} {c : IrqClock r start}

def AfterNmi (r : JobChannel.HTTPS.Agent.KernelRun) (start : Nat) : Prop :=
  ∀ k j, start ≤ j → NmiPair r j → j+2 ≤ k → r.Covered k →
    (r.Covered (k+1) → ¬ Delivered r k) → FetchMode (r.state k)

end JobChannel.HTTPS.Agent.Low.Irq
