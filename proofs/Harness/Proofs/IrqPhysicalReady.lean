import Harness.Proofs.IrqErasedView
import Harness.Proofs.IrqInputAlignment
import Harness.Proofs.IrqCsRefresh

set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 16384
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.Low.Irq

open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Harness.Spec.Runtime
open JobChannel.HTTPS.Agent.Device
variable {s t : PlatformState} {r : JobChannel.HTTPS.Agent.KernelRun} {start : Nat}

def FetchMode (s : PlatformState) : Prop :=
  ReadyToStepCore (clearResumeFlag (clearPending s).cpu) ∧
  s.cpu.CR0.extractLsb' 0 1 = 1#1

end JobChannel.HTTPS.Agent.Low.Irq
