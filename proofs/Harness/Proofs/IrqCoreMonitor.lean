import Harness.Proofs.IrqPending

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 16384
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.Low
open X86Proofs X86 X86.Machine X86.Helpers X86.Runtime Kernel.Spec Kernel.Spec.Platform
open Harness.Spec.Runtime Kernel.Spec.Guarantees Kernel.Spec.Statement Kernel.Spec.Execution
open Kernel.Spec.Layout Device
open scoped X86.Machine.Hardware

namespace IrqTransport

variable {L : LayoutConfig} {e : PlatformEnv} {s : PlatformState}

def monitorInput (m : MonitorState) (s : PlatformState) :=
  {s with cpu := putMonitor m s.cpu}

end IrqTransport

open IrqTransport

end JobChannel.HTTPS.Agent.Low
