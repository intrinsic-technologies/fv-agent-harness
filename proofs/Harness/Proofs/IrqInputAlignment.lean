import Harness.Proofs.IrqCoreNormalize
import Harness.Proofs.IrqCsCore
import Harness.Proofs.IrqLocality

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16384
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.Low.Irq
open X86Proofs X86 X86.Machine X86.Helpers Kernel.Spec Kernel.Spec.Platform
open Harness.Spec.Runtime Kernel.Spec.Guarantees Kernel.Spec.Statement
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
open JobChannel.HTTPS.Agent.Device
open IrqTransport

variable {a b d : RamState} {s t : PlatformState}
  {r : JobChannel.HTTPS.Agent.KernelRun} {i j k start : Nat}

def NmiCaches (r : JobChannel.HTTPS.Agent.KernelRun) (start : Nat) : Prop :=
  ∀ k, start ≤ k → NmiPair r k →
    residual (r.state (k+2)).cpu = residual (r.state k).cpu ∧
    ((r.state (k+2)).cpu.CS = (r.state k).cpu.CS ∨
      (CsMasked (r.state k).cpu.CS ∧
        (r.state (k+2)).cpu.CS = initializedCs (r.state k).cpu.CS))

end JobChannel.HTTPS.Agent.Low.Irq
