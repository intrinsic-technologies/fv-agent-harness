import Harness.Proofs.IrqCoreMap

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 850000
set_option maxRecDepth 16384
namespace JobChannel.HTTPS.Agent.Low.IrqGuard
open X86 X86.Machine X86.Helpers X86.Runtime Kernel.Spec.Platform Kernel.Spec.Layout
open scoped X86.Machine.Hardware

irq_guard Fetch_And_Execute
irq_guard IrqTransport.ordinaryAction

end JobChannel.HTTPS.Agent.Low.IrqGuard
